-- Prove2me | solution 1 for FixedRankGeom.PSD.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:21:13.511812+00:00
-- url     : https://prove2.me/submissions/30bfa5f8-8ede-43ca-9413-cf677e72bbf4

import Mathlib
import Definitions.hex_4b.hex_aa.Def_FixedRankGeom_PSD_Model

open scoped RealInnerProductSpace Matrix ContDiff
open ProjLikeRetr.Retractor

open FixedRankGeom.PSD

namespace P2M_7e16269d

/-- Rayleigh quotients are bounded on a finite-dimensional subspace on which `g` is positive. -/
theorem rayleigh_bdd {F : Type*} [AddCommGroup F] [Module ℝ F] (T : Submodule ℝ F)
    [FiniteDimensional ℝ T] (g H : LinearMap.BilinForm ℝ F) (hgs : ∀ x y, g x y = g y x)
    (hgp : ∀ v ∈ T, v ≠ 0 → 0 < g v v) :
    ∃ M : ℝ, ∀ v ∈ T, |H v v| ≤ M * g v v := by
  classical
  set g' := g.restrict T with hg'
  set H' := H.restrict T with hH'
  have hsymm : g'.IsSymm := ⟨fun x y => by simp [g', hgs]⟩
  haveI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp hsymm)
  have hγ : ∀ i, 0 < g' (v i) (v i) := by
    intro i
    have : ((v i : T) : F) ≠ 0 := by
      intro h
      exact v.ne_zero i (Subtype.ext h)
    simpa [g'] using hgp _ (v i).2 this
  set K : ℝ := ∑ i, ∑ j, |H' (v j) (v i)| with hK
  set Γ : ℝ := ∑ i, 1 / g' (v i) (v i) with hΓ
  have hK0 : 0 ≤ K := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg _))
  refine ⟨K * Γ, ?_⟩
  intro w hw
  set w' : T := ⟨w, hw⟩ with hw'
  have hgw : g w w = g' w' w' := by simp [g', w']
  have hHw : H w w = H' w' w' := by simp [H', w']
  set c := v.repr w' with hc
  have hexp : w' = ∑ i, c i • v i := (v.sum_repr w').symm
  have hg_exp : g' w' w' = ∑ i, c i ^ 2 * g' (v i) (v i) := by
    conv_lhs => rw [hexp]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · ring
    · intro j _ hji
      have : g' (v j) (v i) = 0 := hv hji
      rw [this]
      ring
    · simp
  have hH_exp : H' w' w' = ∑ i, ∑ j, c i * c j * H' (v j) (v i) := by
    conv_lhs => rw [hexp]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  set S := ∑ i, c i ^ 2 with hS
  have hci : ∀ i, c i ^ 2 ≤ S := fun i =>
    Finset.single_le_sum (f := fun j => c j ^ 2) (fun j _ => sq_nonneg (c j)) (Finset.mem_univ i)
  have hSΓ : S ≤ Γ * g' w' w' := by
    rw [hΓ, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have h1 : c i ^ 2 * g' (v i) (v i) ≤ g' w' w' := by
      rw [hg_exp]
      exact Finset.single_le_sum (f := fun j => c j ^ 2 * g' (v j) (v j))
        (fun j _ => mul_nonneg (sq_nonneg _) (hγ j).le) (Finset.mem_univ i)
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (hγ i)]
    exact h1
  have hHS : |H' w' w'| ≤ K * S := by
    rw [hH_exp, hK, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul]
    have : |c i| * |c j| ≤ S := by
      have h1 := hci i
      have h2 := hci j
      nlinarith [sq_abs (c i), sq_abs (c j), sq_nonneg (|c i| - |c j|), abs_nonneg (c i),
        abs_nonneg (c j)]
    calc |c i| * |c j| * |H' (v j) (v i)| ≤ S * |H' (v j) (v i)| :=
          mul_le_mul_of_nonneg_right this (abs_nonneg _)
      _ = |H' (v j) (v i)| * S := mul_comm _ _
  rw [hgw, hHw]
  calc |H' w' w'| ≤ K * S := hHS
    _ ≤ K * (Γ * g' w' w') := mul_le_mul_of_nonneg_left hSΓ hK0
    _ = K * Γ * g' w' w' := by ring

theorem sandwich_mul (α β r x : ℝ) (h1 : α ≤ r) (h2 : r ≤ β) :
    min (α * x) (β * x) ≤ r * x ∧ r * x ≤ max (α * x) (β * x) := by
  rcases le_total 0 x with hx | hx
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right h1 hx),
      (mul_le_mul_of_nonneg_right h2 hx).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right h2 hx),
      (mul_le_mul_of_nonpos_right h1 hx).trans (le_max_left _ _)⟩

theorem finrank_map_of_injOn {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (L : E →ₗ[ℝ] F) (V : Submodule ℝ E) (hinj : Set.InjOn L V)
    (C : Submodule ℝ E) (hC : C ≤ V) :
    Module.finrank ℝ (C.map L) = Module.finrank ℝ C := by
  rw [← LinearMap.range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  intro x y hxy
  apply Subtype.ext
  exact hinj (hC x.2) (hC y.2) hxy

theorem exists_ne_zero_of_finrank {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : Submodule ℝ E) (k : ℕ) (hk : 1 ≤ k) (hCk : Module.finrank ℝ C = k) :
    Nonempty {u : E // u ∈ C ∧ u ≠ 0} := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hbot : C = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    exact h.false ⟨x, hx, hx0⟩
  rw [hbot, finrank_bot] at hCk
  omega

/-- Facts about the inner infimum. -/
theorem inner_bdd {E : Type*} [AddCommGroup E] [Module ℝ E] (W : Submodule ℝ E)
    (g H : LinearMap.BilinForm ℝ E) (hgp : ∀ v ∈ W, v ≠ 0 → 0 < g v v) (M : ℝ)
    (hM : ∀ v ∈ W, |H v v| ≤ M * g v v) (C : Submodule ℝ E) (hC : C ≤ W) :
    BddBelow (Set.range fun u : {u : E // u ∈ C ∧ u ≠ 0} => H u u / g u u) ∧
    BddAbove (Set.range fun u : {u : E // u ∈ C ∧ u ≠ 0} => H u u / g u u) := by
  have key : ∀ u : {u : E // u ∈ C ∧ u ≠ 0}, |H u u / g u u| ≤ M := by
    intro u
    have hg := hgp u.1 (hC u.2.1) u.2.2
    rw [abs_div, abs_of_pos hg, div_le_iff₀ hg]
    exact hM u.1 (hC u.2.1)
  refine ⟨⟨-M, ?_⟩, ⟨M, ?_⟩⟩
  · rintro _ ⟨u, rfl⟩
    exact (abs_le.mp (key u)).1
  · rintro _ ⟨u, rfl⟩
    exact (abs_le.mp (key u)).2

theorem inner_le {E : Type*} [AddCommGroup E] [Module ℝ E] (W : Submodule ℝ E)
    (g H : LinearMap.BilinForm ℝ E) (hgp : ∀ v ∈ W, v ≠ 0 → 0 < g v v) (M : ℝ)
    (hM : ∀ v ∈ W, |H v v| ≤ M * g v v) (C : Submodule ℝ E) (hC : C ≤ W) (k : ℕ) (hk : 1 ≤ k)
    (hCk : Module.finrank ℝ C = k) :
    (⨅ u : {u : E // u ∈ C ∧ u ≠ 0}, H u u / g u u) ≤ M := by
  haveI := exists_ne_zero_of_finrank C k hk hCk
  obtain ⟨u⟩ := this
  have hg := hgp u.1 (hC u.2.1) u.2.2
  have h1 : H u u / g u u ≤ M := by
    rw [div_le_iff₀ hg]
    exact (le_abs_self _).trans (hM u.1 (hC u.2.1))
  exact (ciInf_le (inner_bdd W g H hgp M hM C hC).1 u).trans h1

end P2M_7e16269d

open P2M_7e16269d

theorem solution {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (V : Submodule ℝ E) (T : Submodule ℝ F) (d : ℕ)
    (hV : Module.finrank ℝ V = d) (hT : Module.finrank ℝ T = d)
    (gV : LinearMap.BilinForm ℝ E) (hgVs : ∀ x y, gV x y = gV y x)
    (hgVp : ∀ v ∈ V, v ≠ 0 → 0 < gV v v)
    (gT : LinearMap.BilinForm ℝ F) (hgTs : ∀ x y, gT x y = gT y x)
    (hgTp : ∀ v ∈ T, v ≠ 0 → 0 < gT v v)
    (HV : LinearMap.BilinForm ℝ E) (hHVs : ∀ x y, HV x y = HV y x)
    (HT : LinearMap.BilinForm ℝ F) (hHTs : ∀ x y, HT x y = HT y x)
    (L : E →ₗ[ℝ] F) (hL : Set.BijOn L V T)
    (h12 : ∀ θ ∈ V, HV θ θ = HT (L θ) (L θ))
    (α β : ℝ) (hα : 0 ≤ α) (hαβ : α ≤ β)
    (h13 : ∀ θ ∈ V, α * gV θ θ ≤ gT (L θ) (L θ) ∧ gT (L θ) (L θ) ≤ β * gV θ θ) :
    ∀ k, 1 ≤ k → k ≤ d →
      IsSandwiched (kthEig (fun a b => gV a b) (fun v => HV v v) V k)
        (α * kthEig (fun a b => gT a b) (fun v => HT v v) T k)
        (β * kthEig (fun a b => gT a b) (fun v => HT v v) T k) := by
  intro k hk1 hkd
  have hβ : 0 ≤ β := hα.trans hαβ
  set φ : ℝ → ℝ := fun x => min (α * x) (β * x) with hφ
  set ψ : ℝ → ℝ := fun x => max (α * x) (β * x) with hψ
  have φmono : Monotone φ := fun x y hxy =>
    min_le_min (mul_le_mul_of_nonneg_left hxy hα) (mul_le_mul_of_nonneg_left hxy hβ)
  have ψmono : Monotone ψ := fun x y hxy =>
    max_le_max (mul_le_mul_of_nonneg_left hxy hα) (mul_le_mul_of_nonneg_left hxy hβ)
  have φcont : Continuous φ := by fun_prop
  have ψcont : Continuous ψ := by fun_prop
  -- injectivity facts
  have hL0 : ∀ u ∈ V, u ≠ 0 → L u ≠ 0 := by
    intro u hu hu0 hLu
    apply hu0
    apply hL.injOn hu V.zero_mem
    rw [hLu, map_zero]
  -- pointwise sandwich
  have hpt : ∀ u ∈ V, u ≠ 0 →
      φ (HT (L u) (L u) / gT (L u) (L u)) ≤ HV u u / gV u u ∧
        HV u u / gV u u ≤ ψ (HT (L u) (L u) / gT (L u) (L u)) := by
    intro u hu hu0
    have ha := hgVp u hu hu0
    have hb := hgTp (L u) (hL.mapsTo hu) (hL0 u hu hu0)
    have heq : HV u u / gV u u =
        (gT (L u) (L u) / gV u u) * (HT (L u) (L u) / gT (L u) (L u)) := by
      rw [h12 u hu]
      field_simp
    rw [heq]
    obtain ⟨h1, h2⟩ := h13 u hu
    exact sandwich_mul α β _ _ ((le_div_iff₀ ha).mpr h1) ((div_le_iff₀ ha).mpr h2)
  -- finite-dimensionality and bounds
  haveI : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  haveI : FiniteDimensional ℝ T := Module.finite_of_finrank_pos (by omega)
  obtain ⟨MV, hMV⟩ := rayleigh_bdd V gV HV hgVs hgVp
  obtain ⟨MT, hMT⟩ := rayleigh_bdd T gT HT hgTs hgTp
  -- the index types
  let SV := {C : Submodule ℝ E // C ≤ V ∧ Module.finrank ℝ C = k}
  let ST := {C : Submodule ℝ F // C ≤ T ∧ Module.finrank ℝ C = k}
  let mV : SV → ℝ := fun C => ⨅ u : {u : E // u ∈ C.1 ∧ u ≠ 0}, HV u u / gV u u
  let mT : ST → ℝ := fun D => ⨅ w : {w : F // w ∈ D.1 ∧ w ≠ 0}, HT w w / gT w w
  show IsSandwiched (⨆ C : SV, mV C) (α * ⨆ D : ST, mT D) (β * ⨆ D : ST, mT D)
  -- the maps between index types
  let Φ : SV → ST := fun C => ⟨C.1.map L, by
      rw [Submodule.map_le_iff_le_comap]
      intro x hx
      exact hL.mapsTo (C.2.1 hx), by
      rw [finrank_map_of_injOn L V hL.injOn C.1 C.2.1, C.2.2]⟩
  have hΨmap : ∀ D : ST, (D.1.comap L ⊓ V).map L = D.1 := by
    intro D
    apply le_antisymm
    · exact (Submodule.map_mono inf_le_left).trans (Submodule.map_comap_le _ _)
    · intro w hw
      obtain ⟨v, hv, hvw⟩ := hL.surjOn (D.2.1 hw)
      exact ⟨v, ⟨by simpa [Submodule.mem_comap, hvw] using hw, hv⟩, hvw⟩
  let Ψ : ST → SV := fun D => ⟨D.1.comap L ⊓ V, inf_le_right, by
      rw [← finrank_map_of_injOn L V hL.injOn _ inf_le_right, hΨmap D, D.2.2]⟩
  have bddV : BddAbove (Set.range mV) := by
    refine ⟨MV, ?_⟩
    rintro _ ⟨C, rfl⟩
    exact inner_le V gV HV hgVp MV hMV C.1 C.2.1 k hk1 C.2.2
  have bddT : BddAbove (Set.range mT) := by
    refine ⟨MT, ?_⟩
    rintro _ ⟨D, rfl⟩
    exact inner_le T gT HT hgTp MT hMT D.1 D.2.1 k hk1 D.2.2
  rcases isEmpty_or_nonempty SV with hSV | hSV
  · haveI : IsEmpty ST := ⟨fun D => hSV.false (Ψ D)⟩
    simp only [Real.iSup_of_isEmpty, mul_zero]
    exact ⟨min_le_left _ _ |>.trans le_rfl, le_rfl.trans (le_max_left _ _)⟩
  haveI : Nonempty ST := ⟨Φ hSV.some⟩
  constructor
  · -- lower bound
    show φ (⨆ D : ST, mT D) ≤ ⨆ C : SV, mV C
    rw [Monotone.map_ciSup_of_continuousAt φcont.continuousAt φmono bddT]
    apply ciSup_le
    intro D
    refine le_trans ?_ (le_ciSup bddV (Ψ D))
    haveI := exists_ne_zero_of_finrank (Ψ D).1 k hk1 (Ψ D).2.2
    apply le_ciInf
    intro u
    have huV : u.1 ∈ V := u.2.1.2
    have hLuD : L u.1 ∈ D.1 := u.2.1.1
    have h1 : mT D ≤ HT (L u.1) (L u.1) / gT (L u.1) (L u.1) :=
      ciInf_le (inner_bdd T gT HT hgTp MT hMT D.1 D.2.1).1 ⟨L u.1, hLuD, hL0 u.1 huV u.2.2⟩
    exact (φmono h1).trans (hpt u.1 huV u.2.2).1
  · -- upper bound
    show ⨆ C : SV, mV C ≤ ψ (⨆ D : ST, mT D)
    apply ciSup_le
    intro C
    refine le_trans ?_ (ψmono (le_ciSup bddT (Φ C)))
    haveI := exists_ne_zero_of_finrank (Φ C).1 k hk1 (Φ C).2.2
    show mV C ≤ ψ (⨅ w : {w : F // w ∈ C.1.map L ∧ w ≠ 0}, HT w w / gT w w)
    rw [Monotone.map_ciInf_of_continuousAt ψcont.continuousAt ψmono
      (inner_bdd T gT HT hgTp MT hMT (Φ C).1 (Φ C).2.1).1]
    apply le_ciInf
    intro w
    obtain ⟨u, huC, huw⟩ := Submodule.mem_map.mp w.2.1
    have huV : u ∈ V := C.2.1 huC
    have hu0 : u ≠ 0 := by
      rintro rfl
      apply w.2.2
      rw [← huw, map_zero]
    have h1 : mV C ≤ HV u u / gV u u :=
      ciInf_le (inner_bdd V gV HV hgVp MV hMV C.1 C.2.1).1 ⟨u, huC, hu0⟩
    rw [← huw]
    exact h1.trans (hpt u huV hu0).2
