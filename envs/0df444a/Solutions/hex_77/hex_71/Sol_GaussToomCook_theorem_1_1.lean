-- Prove2me | solution 1 for GaussToomCook.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:54:07.63439+00:00
-- url     : https://prove2.me/submissions/159c127b-a9fb-4789-9a3f-29383008d374

import Mathlib
import Definitions.hex_37.hex_39.Def_GaussToomCook_IsEvalPoints
import Definitions.hex_8c.hex_c4.Def_GaussToomCook_vandMatrix
import Definitions.hex_bd.hex_ef.Def_GaussToomCook_IsInterpolation
import Definitions.hex_b8.hex_bc.Def_GaussToomCook_Nr

namespace CoreAux2
open Module

noncomputable def gb : Basis (Fin 2) ℤ GaussianInt :=
  Basis.ofEquivFun
    { toFun := fun z => ![z.re, z.im]
      invFun := fun v => ⟨v 0, v 1⟩
      map_add' := by intro x y; ext i; fin_cases i <;> simp
      map_smul' := by intro c x; ext i; fin_cases i <;> simp
      left_inv := by intro z; simp
      right_inv := by intro v; ext i; fin_cases i <;> simp }

instance : Module.Free ℤ GaussianInt := Module.Free.of_basis gb
instance : Module.Finite ℤ GaussianInt := Module.Finite.of_basis gb

theorem gb_repr (z : GaussianInt) (i : Fin 2) : gb.repr z i = ![z.re, z.im] i := by
  simp [gb]

theorem gb_apply0 : gb 0 = (⟨1, 0⟩ : GaussianInt) := by
  simp [gb]

theorem gb_apply1 : gb 1 = (⟨0, 1⟩ : GaussianInt) := by
  simp [gb]

theorem norm_eq (x : GaussianInt) : Algebra.norm ℤ x = Zsqrtd.norm x := by
  rw [Algebra.norm_eq_matrix_det gb]
  rw [Matrix.det_fin_two]
  have h0 : ∀ i j, (Algebra.leftMulMatrix gb x) i j = gb.repr (x * gb j) i := by
    intro i j; simp [Algebra.leftMulMatrix_eq_repr_mul]
  simp only [h0, gb_repr, gb_apply0, gb_apply1]
  simp [Zsqrtd.norm]

theorem card_quot (p : GaussianInt) (hp : p ≠ 0) :
    Nat.card (GaussianInt ⧸ Ideal.span {p}) = (Zsqrtd.norm p).natAbs := by
  have := Ideal.absNorm_span_singleton (S := GaussianInt) p
  rw [norm_eq] at this
  rw [← this, Ideal.absNorm_apply]
  rfl

end CoreAux2
namespace CoreAux

variable (P : Ideal GaussianInt) [hM : P.IsMaximal]

noncomputable section

abbrev Rl := Localization.AtPrime P

lemma unit_phi (y : P.primeCompl) : IsUnit (GaussianInt.toComplex (y : GaussianInt)) := by
  have : (y : GaussianInt) ≠ 0 := fun h => y.2 (h ▸ P.zero_mem)
  exact isUnit_iff_ne_zero.mpr (by simpa using this)

lemma unit_red (y : P.primeCompl) : IsUnit (Ideal.Quotient.mk P (y : GaussianInt)) := by
  letI := Ideal.Quotient.field P
  refine isUnit_iff_ne_zero.mpr ?_
  intro h
  exact y.2 (Ideal.Quotient.eq_zero_iff_mem.mp h)

def phi : Rl P →+* ℂ :=
  IsLocalization.lift (M := P.primeCompl) (g := GaussianInt.toComplex) (unit_phi P)

def red : Rl P →+* (GaussianInt ⧸ P) :=
  IsLocalization.lift (M := P.primeCompl) (g := Ideal.Quotient.mk P) (unit_red P)

lemma phi_alg (x : GaussianInt) : phi P (algebraMap GaussianInt (Rl P) x) = GaussianInt.toComplex x := by
  simp [phi]

lemma red_alg (x : GaussianInt) : red P (algebraMap GaussianInt (Rl P) x) = Ideal.Quotient.mk P x := by
  simp [red]

lemma phi_inj : Function.Injective (phi P) := by
  unfold phi
  rw [IsLocalization.lift_injective_iff]
  intro x y
  rw [IsLocalization.injective (Rl P) (M := P.primeCompl) (by
    intro y hy; exact mem_nonZeroDivisors_of_ne_zero (fun h => hy (h ▸ P.zero_mem))) |>.eq_iff]
  exact GaussianInt.toComplex_inj.symm

instance : Algebra (Rl P) ℂ := (phi P).toAlgebra

lemma smul_eq (r : Rl P) (z : ℂ) : r • z = phi P r * z := by
  rw [Algebra.smul_def]; rfl

variable (n : ℕ)

def iota : (Fin n → Rl P) →ₗ[Rl P] (Fin n → ℂ) where
  toFun x j := phi P (x j)
  map_add' x y := by ext j; simp
  map_smul' r x := by ext j; simp [smul_eq]

lemma iota_inj : Function.Injective (iota P n) := by
  intro x y h
  ext j
  exact phi_inj P (congrFun h j)

def Sat (W : List (Fin n → ℂ)) : Submodule (Rl P) (Fin n → Rl P) :=
  (Submodule.span (Rl P) {v | v ∈ W}).comap (iota P n)

def rc (x : Fin n → Rl P) : Fin n → (GaussianInt ⧸ P) := fun j => red P (x j)

instance fieldQ : Field (GaussianInt ⧸ P) := Ideal.Quotient.field P

def E (W : List (Fin n → ℂ)) : Submodule (GaussianInt ⧸ P) (Fin n → (GaussianInt ⧸ P)) :=
  Submodule.span (GaussianInt ⧸ P) (rc P n '' (Sat P n W : Set (Fin n → Rl P)))


lemma rc_add (x y : Fin n → Rl P) : rc P n (x + y) = rc P n x + rc P n y := by
  ext j; simp [rc]

lemma rc_smul (t : Rl P) (x : Fin n → Rl P) : rc P n (t • x) = red P t • rc P n x := by
  ext j; simp [rc]

lemma rc_sub (x y : Fin n → Rl P) : rc P n (x - y) = rc P n x - rc P n y := by
  ext j; simp [rc]

lemma E_step_le (hP0 : P ≠ ⊥) (W : List (Fin n → ℂ)) (w : Fin n → ℂ) :
    Module.finrank (GaussianInt ⧸ P) (E P n (W ++ [w])) ≤
      Module.finrank (GaussianInt ⧸ P) (E P n W) + 1 := by
  haveI : IsDiscreteValuationRing (Rl P) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain GaussianInt hP0 (Rl P)
  let A : Submodule (Rl P) (Rl P) :=
    { carrier := {a | ∃ y : Fin n → Rl P, iota P n y - a • w ∈ Submodule.span (Rl P) {v | v ∈ W}}
      add_mem' := by
        rintro a b ⟨y, hy⟩ ⟨z, hz⟩
        refine ⟨y + z, ?_⟩
        have := Submodule.add_mem _ hy hz
        convert this using 1
        simp [add_smul]; abel
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro t a ⟨y, hy⟩
        refine ⟨t • y, ?_⟩
        have := Submodule.smul_mem _ t hy
        convert this using 1
        simp [smul_sub, mul_smul] }
  obtain ⟨a0, ha0⟩ := (Submodule.IsPrincipal.principal A)
  have ha0mem : a0 ∈ A := by
    have : a0 ∈ Submodule.span (Rl P) {a0} := Submodule.mem_span_singleton_self a0
    rw [← ha0] at this; exact this
  obtain ⟨y0, hy0⟩ := ha0mem
  have key : E P n (W ++ [w]) ≤ E P n W ⊔ Submodule.span (GaussianInt ⧸ P) {rc P n y0} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    have hx' : iota P n x ∈ Submodule.span (Rl P) (insert w {v | v ∈ W}) := by
      have : {v | v ∈ W ++ [w]} = insert w {v | v ∈ W} := by
        ext v; simp [or_comm]
      have h := hx
      simp only [Sat, Submodule.mem_comap, this] at h
      exact h
    obtain ⟨a, l, hl, hxl⟩ := Submodule.mem_span_insert.mp hx'
    have haA : a ∈ A := ⟨x, by rw [hxl]; simpa using hl⟩
    rw [ha0] at haA
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp haA
    have hz : x - t • y0 ∈ Sat P n W := by
      simp only [Sat, Submodule.mem_comap, map_sub, map_smul]
      have h1 : iota P n y0 = a0 • w + (iota P n y0 - a0 • w) := by abel
      have : iota P n x - t • iota P n y0 = l - t • (iota P n y0 - a0 • w) := by
        rw [hxl, h1]
        simp only [smul_add, smul_assoc]
        abel
      rw [this]
      exact Submodule.sub_mem _ hl (Submodule.smul_mem _ t hy0)
    have h2 : rc P n x = rc P n (x - t • y0) + red P t • rc P n y0 := by
      rw [← rc_smul, ← rc_add]; congr 1; abel
    rw [h2]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨_, hz, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  calc Module.finrank (GaussianInt ⧸ P) (E P n (W ++ [w]))
      ≤ Module.finrank (GaussianInt ⧸ P) (E P n W ⊔ Submodule.span (GaussianInt ⧸ P) {rc P n y0} : Submodule (GaussianInt ⧸ P) (Fin n → (GaussianInt ⧸ P))) :=
        Submodule.finrank_mono key
    _ ≤ Module.finrank (GaussianInt ⧸ P) (E P n W) +
        Module.finrank (GaussianInt ⧸ P) (Submodule.span (GaussianInt ⧸ P) {rc P n y0}) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ _ := by
        gcongr
        by_cases h0 : rc P n y0 = 0
        · rw [h0, Submodule.span_zero_singleton]; simp
        · rw [finrank_span_singleton h0]


lemma smul_cast (l : GaussianInt) (v : Fin n → ℂ) :
    GaussianInt.toComplex l • v = (algebraMap GaussianInt (Rl P) l) • v := by
  ext j; simp [smul_eq, phi_alg]

lemma E_mono_of_mem (W : List (Fin n → ℂ)) (w : Fin n → ℂ)
    (hw : w ∈ Submodule.span (Rl P) {v | v ∈ W}) :
    Module.finrank (GaussianInt ⧸ P) (E P n (W ++ [w])) ≤ Module.finrank (GaussianInt ⧸ P) (E P n W) := by
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  apply Set.image_mono
  intro x hx
  have : {v | v ∈ W ++ [w]} = insert w {v | v ∈ W} := by
    ext v; simp [or_comm]
  simp only [Sat, SetLike.mem_coe, Submodule.mem_comap, this, Submodule.span_insert_eq_span hw] at hx
  exact hx

lemma numDiv_lin (Q : GaussianInt → Prop) (a b : ℕ) (l m : GaussianInt) (prog : List GaussToomCook.Step) :
    GaussToomCook.numDiv Q (GaussToomCook.Step.lin a b l m :: prog) = GaussToomCook.numDiv Q prog := by
  classical
  have h : GaussToomCook.Step.divisor? (GaussToomCook.Step.lin a b l m) = none := rfl
  simp [GaussToomCook.numDiv, List.filterMap_cons, h]

open Classical in
lemma numDiv_div (Q : GaussianInt → Prop) (a : ℕ) (l : GaussianInt) (prog : List GaussToomCook.Step) :
    GaussToomCook.numDiv Q (GaussToomCook.Step.div a l :: prog) =
      (if Q l then 1 else 0) + GaussToomCook.numDiv Q prog := by
  have h : GaussToomCook.Step.divisor? (GaussToomCook.Step.div a l) = some l := rfl
  simp [GaussToomCook.numDiv, List.filterMap_cons, h, List.filter_cons]
  split_ifs <;> simp <;> omega

lemma run_le (hP0 : P ≠ ⊥) : ∀ (prog : List GaussToomCook.Step) (W0 W : List (Fin n → ℂ)),
    GaussToomCook.run W0 prog = some W →
    Module.finrank (GaussianInt ⧸ P) (E P n W) ≤
      Module.finrank (GaussianInt ⧸ P) (E P n W0) + GaussToomCook.numDiv (fun l => l ∈ P) prog := by
  intro prog
  induction prog with
  | nil =>
    intro W0 W h
    simp [GaussToomCook.run] at h
    subst h
    simp [GaussToomCook.numDiv]
  | cons s prog ih =>
    intro W0 W h
    simp only [GaussToomCook.run] at h
    rcases hs : s.apply W0 with _ | w
    · rw [hs] at h; simp at h
    · rw [hs] at h
      simp only at h
      have hih := ih _ _ h
      cases s with
      | lin a b l m =>
        rw [numDiv_lin]
        have hw : w ∈ Submodule.span (Rl P) {v | v ∈ W0} := by
          unfold GaussToomCook.Step.apply at hs
          rcases ha : W0[a]? with _ | v <;> rcases hb : W0[b]? with _ | u <;> simp [ha, hb] at hs
          subst hs
          rw [smul_cast P n, smul_cast P n]
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (List.mem_of_getElem? ha)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (List.mem_of_getElem? hb)))
        have := E_mono_of_mem P n W0 w hw
        omega
      | div a l =>
        rw [numDiv_div]
        by_cases hl : l ∈ P
        · have := E_step_le P n hP0 W0 w
          simp [hl]
          omega
        · have hw : w ∈ Submodule.span (Rl P) {v | v ∈ W0} := by
            unfold GaussToomCook.Step.apply at hs
            by_cases hl0 : l = 0
            · simp [hl0] at hs
            rcases ha : W0[a]? with _ | v <;> simp [ha, hl0] at hs
            subst hs
            obtain ⟨u, hu⟩ := IsLocalization.map_units (Rl P) (⟨l, hl⟩ : P.primeCompl)
            have hphi : phi P (↑u⁻¹ : Rl P) = (GaussianInt.toComplex l)⁻¹ := by
              have h1 : phi P (↑u : Rl P) * phi P (↑u⁻¹ : Rl P) = 1 := by
                rw [← map_mul]; simp
              have h2 : phi P (↑u : Rl P) = GaussianInt.toComplex l := by
                rw [hu]; exact phi_alg P l
              rw [h2] at h1
              exact (eq_inv_of_mul_eq_one_right h1)
            have : (GaussianInt.toComplex l)⁻¹ • v = (↑u⁻¹ : Rl P) • v := by
              ext j; simp [smul_eq, hphi]
            rw [this]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (List.mem_of_getElem? ha))
          have := E_mono_of_mem P n W0 w hw
          simp [hl]
          omega

lemma E_top (W : List (Fin n → ℂ)) (h : ∀ c : Fin n, (Pi.single c 1 : Fin n → ℂ) ∈ W) :
    E P n W = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun (GaussianInt ⧸ P) (Fin n)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨c, rfl⟩
  apply Submodule.subset_span
  refine ⟨Pi.single c 1, ?_, ?_⟩
  · have : iota P n (Pi.single c 1) = Pi.single c 1 := by
      ext j; by_cases hj : j = c
      · subst hj; simp [iota]
      · simp [iota, Pi.single_apply, hj]
    simp only [Sat, SetLike.mem_coe, Submodule.mem_comap, this]
    exact Submodule.subset_span (h c)
  · ext j; by_cases hj : j = c
    · subst hj; simp [rc]
    · simp [rc, Pi.single_apply, hj]

lemma E_init (A : Matrix (Fin n) (Fin n) GaussianInt) :
    Module.finrank (GaussianInt ⧸ P)
      (E P n (List.ofFn fun j c => GaussianInt.toComplex (A j c))) ≤
    Module.finrank (GaussianInt ⧸ P)
      (Submodule.span (GaussianInt ⧸ P) (Set.range fun j c => Ideal.Quotient.mk P (A j c))) := by
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, rfl⟩
  simp only [Sat, SetLike.mem_coe, Submodule.mem_comap] at hx
  have hset : {v | v ∈ List.ofFn fun j c => GaussianInt.toComplex (A j c)} =
      Set.range (fun j c => GaussianInt.toComplex (A j c)) := by
    ext v; simp [List.mem_ofFn]
  rw [hset] at hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (Rl P)).mp hx
  let yrow : Fin n → Fin n → Rl P := fun i j => algebraMap GaussianInt (Rl P) (A i j)
  have hy : ∀ i, iota P n (yrow i) = fun c => GaussianInt.toComplex (A i c) := by
    intro i; ext j; simp [iota, yrow, phi_alg]
  have hx2 : x = ∑ i, c i • yrow i := by
    apply iota_inj P n
    rw [map_sum]
    simp only [map_smul, hy]
    exact hc.symm
  rw [hx2]
  have : rc P n (∑ i, c i • yrow i) = ∑ i, red P (c i) • (fun j => Ideal.Quotient.mk P (A i j)) := by
    ext j; simp [rc, yrow, red_alg, Finset.sum_apply]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem core (hP0 : P ≠ ⊥) (A : Matrix (Fin n) (Fin n) GaussianInt) (prog : List GaussToomCook.Step)
    (W : List (Fin n → ℂ))
    (hrun : GaussToomCook.run (List.ofFn fun j c => GaussianInt.toComplex (A j c)) prog = some W)
    (hq : ∀ c : Fin n, (Pi.single c 1 : Fin n → ℂ) ∈ W) :
    n ≤ Module.finrank (GaussianInt ⧸ P)
      (Submodule.span (GaussianInt ⧸ P) (Set.range fun j c => Ideal.Quotient.mk P (A j c)))
      + GaussToomCook.numDiv (fun l => l ∈ P) prog := by
  have h1 := run_le P n hP0 prog _ _ hrun
  have h2 := E_init P n A
  have h3 : Module.finrank (GaussianInt ⧸ P) (E P n W) = n := by
    rw [E_top P n W hq]; simp
  omega

end

end CoreAux

namespace CoreAux3

lemma rank_le (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (hn : 0 < n)
    (x y : Fin n → F) :
    Module.finrank F (Submodule.span F (Set.range fun (j : Fin n) (c : Fin n) =>
      x j ^ (c : ℕ) * y j ^ (n - 1 - (c : ℕ)))) ≤ Fintype.card F + 1 := by
  let last : Fin n := ⟨n - 1, by omega⟩
  let T : Finset (Fin n → F) :=
    (Finset.univ.image (fun t : F => fun c : Fin n => t ^ (c : ℕ))) ∪ {Pi.single last 1}
  have hT : Set.range (fun (j : Fin n) (c : Fin n) => x j ^ (c : ℕ) * y j ^ (n - 1 - (c : ℕ)))
      ⊆ (Submodule.span F (T : Set (Fin n → F)) : Set (Fin n → F)) := by
    rintro _ ⟨j, rfl⟩
    by_cases hy : y j = 0
    · have : (fun c : Fin n => x j ^ (c : ℕ) * y j ^ (n - 1 - (c : ℕ))) =
          x j ^ (n - 1) • (Pi.single last 1 : Fin n → F) := by
        ext c
        by_cases hc : c = last
        · subst hc; simp [last]
        · have : (c : ℕ) ≠ n - 1 := fun h => hc (Fin.ext h)
          have h2 : n - 1 - (c : ℕ) ≠ 0 := by have := c.2; omega
          simp [hc, hy, zero_pow h2]
      show (fun c : Fin n => x j ^ (c : ℕ) * y j ^ (n - 1 - (c : ℕ))) ∈ Submodule.span F (T : Set (Fin n → F))
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [T]))
    · have : (fun c : Fin n => x j ^ (c : ℕ) * y j ^ (n - 1 - (c : ℕ))) =
          y j ^ (n - 1) • (fun c : Fin n => (x j / y j) ^ (c : ℕ)) := by
        ext c
        have hc : (c : ℕ) ≤ n - 1 := by have := c.2; omega
        have h1 : y j ^ (n - 1) = y j ^ (c : ℕ) * y j ^ (n - 1 - (c : ℕ)) := by
          rw [← pow_add]; congr 1; omega
        simp only [Pi.smul_apply, smul_eq_mul, div_pow]
        rw [h1]
        field_simp
      show (fun c : Fin n => x j ^ (c : ℕ) * y j ^ (n - 1 - (c : ℕ))) ∈ Submodule.span F (T : Set (Fin n → F))
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [T]))
  calc Module.finrank F (Submodule.span F (Set.range fun (j : Fin n) (c : Fin n) =>
      x j ^ (c : ℕ) * y j ^ (n - 1 - (c : ℕ))))
      ≤ Module.finrank F (Submodule.span F (T : Set (Fin n → F))) :=
        Submodule.finrank_mono (Submodule.span_le.mpr hT)
    _ ≤ T.card := finrank_span_finset_le_card T
    _ ≤ Fintype.card F + 1 := by
        refine (Finset.card_union_le _ _).trans ?_
        simp only [Finset.card_singleton]
        gcongr
        exact (Finset.card_image_le).trans (by simp)

end CoreAux3

open GaussToomCook

theorem nine_three (k : ℕ) (hk : 0 < k) (S : Fin (2 * k - 1) → GaussianInt × GaussianInt)
    (hS : IsEvalPoints k S) (prog : List Step) (hprog : IsInterpolation k S prog)
    (p : GaussianInt) (hp : Prime p) :
    2 * (k : ℤ) - 2 - (Nr p : ℤ) ≤ (numDiv (fun l => p ∣ l) prog : ℤ) := by
  classical
  have hP0 : Ideal.span {p} ≠ ⊥ := by
    simpa using hp.ne_zero
  haveI hPp : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  haveI : (Ideal.span {p}).IsMaximal := Ideal.IsPrime.isMaximal hPp hP0
  set P : Ideal GaussianInt := Ideal.span {p} with hPdef
  obtain ⟨W, hrun, hq⟩ := hprog
  have hrun' : run (List.ofFn fun j c => GaussianInt.toComplex (vandMatrix k S j c)) prog = some W := hrun
  have hcore := CoreAux.core P (2 * k - 1) hP0 (vandMatrix k S) prog W hrun' hq
  have hnd : numDiv (fun l => l ∈ P) prog = numDiv (fun l => p ∣ l) prog := by
    congr 1; funext l; simp [hPdef, Ideal.mem_span_singleton]
  rw [hnd] at hcore
  letI : Field (GaussianInt ⧸ P) := CoreAux.fieldQ P
  haveI : Finite (GaussianInt ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P hP0
  letI : Fintype (GaussianInt ⧸ P) := Fintype.ofFinite _
  have hcard : Fintype.card (GaussianInt ⧸ P) = Nr p := by
    rw [← Nat.card_eq_fintype_card, hPdef, CoreAux2.card_quot p hp.ne_zero]; rfl
  have hrk := CoreAux3.rank_le (GaussianInt ⧸ P) (2 * k - 1) (by omega)
    (fun j => Ideal.Quotient.mk P (S j).1) (fun j => Ideal.Quotient.mk P (S j).2)
  have heq : (fun j c => Ideal.Quotient.mk P (vandMatrix k S j c)) =
      fun (j : Fin (2 * k - 1)) (c : Fin (2 * k - 1)) =>
        (Ideal.Quotient.mk P (S j).1) ^ (c : ℕ) * (Ideal.Quotient.mk P (S j).2) ^ (2 * k - 1 - 1 - (c : ℕ)) := by
    funext j c
    simp only [vandMatrix, Matrix.projVandermonde_apply, map_mul, map_pow]
    have : (c.rev : ℕ) = 2 * k - 1 - 1 - (c : ℕ) := by rw [Fin.val_rev]; omega
    rw [this]
  rw [heq] at hcore
  have := hcore.trans (Nat.add_le_add_right hrk _)
  rw [hcard] at this
  have h3 : (2 * k - 1 : ℕ) = 2 * k - 1 := rfl
  zify [show 1 ≤ 2 * k by omega] at this ⊢
  omega

lemma prime_of_norm (q : ℕ) (hq : Nat.Prime q) (x : GaussianInt) (hx : Zsqrtd.norm x = q) :
    Prime x := by
  have hnn : ∀ y : GaussianInt, 0 ≤ Zsqrtd.norm y := fun y => GaussianInt.norm_nonneg y
  have hunit : ∀ y : GaussianInt, IsUnit y ↔ Zsqrtd.norm y = 1 := by
    intro y
    rw [Zsqrtd.isUnit_iff_norm_isUnit, Int.isUnit_iff]
    constructor
    · rintro (h | h)
      · exact h
      · have := hnn y; omega
    · exact Or.inl
  have hirr : Irreducible x := by
    refine ⟨?_, ?_⟩
    · rw [hunit, hx]; have := hq.one_lt; omega
    · intro a b hab
      have hn : Zsqrtd.norm a * Zsqrtd.norm b = q := by rw [← Zsqrtd.norm_mul, ← hab, hx]
      have h1 : (Zsqrtd.norm a).natAbs * (Zsqrtd.norm b).natAbs = q := by
        have := congrArg Int.natAbs hn
        simpa [Int.natAbs_mul] using this
      rcases (Nat.prime_mul_iff.mp (h1 ▸ hq)) with ⟨_, h⟩ | ⟨_, h⟩
      · right; rw [hunit]; have := hnn b; omega
      · left; rw [hunit]; have := hnn a; omega
  exact hirr.prime

lemma numDiv_mono (P Q : GaussianInt → Prop) (h : ∀ l, P l → Q l) (prog : List Step) :
    numDiv P prog ≤ numDiv Q prog := by
  classical
  unfold numDiv
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro l _ hl
  simp only [decide_eq_true_eq] at hl ⊢
  exact h l hl

theorem solution (k : ℕ) (hk : 2 ≤ k) (S : Fin (2 * k - 1) → GaussianInt × GaussianInt)
    (hS : IsEvalPoints k S) (prog : List Step) (hprog : IsInterpolation k S prog) :
    2 * (k : ℤ) - 4 ≤ (numDiv (fun l => ¬ IsUnit l) prog : ℤ) ∧
    2 * (k : ℤ) - 7 ≤ (numDiv (fun l => ¬ ∃ (m : ℕ) (u : GaussianIntˣ),
      l = (u : GaussianInt) * (⟨1, 1⟩ : GaussianInt) ^ m) prog : ℤ) := by
  have hp1 : Prime (⟨1, 1⟩ : GaussianInt) := prime_of_norm 2 Nat.prime_two _ (by simp [Zsqrtd.norm])
  have hp2 : Prime (⟨2, 1⟩ : GaussianInt) := prime_of_norm 5 (by norm_num) _ (by simp [Zsqrtd.norm])
  have hN1 : Nr (⟨1, 1⟩ : GaussianInt) = 2 := by simp [Nr, Zsqrtd.norm]
  have hN2 : Nr (⟨2, 1⟩ : GaussianInt) = 5 := by simp [Nr, Zsqrtd.norm]
  have h1 := nine_three k (by omega) S hS prog hprog _ hp1
  have h2 := nine_three k (by omega) S hS prog hprog _ hp2
  rw [hN1] at h1
  rw [hN2] at h2
  constructor
  · have : numDiv (fun l => (⟨1, 1⟩ : GaussianInt) ∣ l) prog ≤ numDiv (fun l => ¬ IsUnit l) prog := by
      apply numDiv_mono
      intro l hl hu
      have h1 : IsUnit (⟨1, 1⟩ : GaussianInt) := isUnit_of_dvd_unit hl hu
      rw [Zsqrtd.isUnit_iff_norm_isUnit, Int.isUnit_iff] at h1
      simp [Zsqrtd.norm] at h1
    have := Nat.cast_le (α := ℤ) |>.mpr this
    push_cast at h1 ⊢
    omega
  · have : numDiv (fun l => (⟨2, 1⟩ : GaussianInt) ∣ l) prog ≤ numDiv (fun l => ¬ ∃ (m : ℕ) (u : GaussianIntˣ),
      l = (u : GaussianInt) * (⟨1, 1⟩ : GaussianInt) ^ m) prog := by
      apply numDiv_mono
      rintro l hl ⟨m, u, rfl⟩
      have hd : (⟨2, 1⟩ : GaussianInt) ∣ (⟨1, 1⟩ : GaussianInt) := by
        rcases hp2.dvd_or_dvd hl with h | h
        · have : IsUnit (⟨2, 1⟩ : GaussianInt) := isUnit_of_dvd_unit h u.isUnit
          exact absurd this hp2.not_unit
        · exact hp2.dvd_of_dvd_pow h
      obtain ⟨c, hc⟩ := hd
      have := congrArg Zsqrtd.norm hc
      rw [Zsqrtd.norm_mul] at this
      simp [Zsqrtd.norm] at this
      omega
    have := Nat.cast_le (α := ℤ) |>.mpr this
    push_cast at h2 ⊢
    omega
