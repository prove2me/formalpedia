-- Prove2me | solution 1 for BraidsLinksMCG.artin_centralizer_conj_form_common_power_v1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:23:50.217112+00:00
-- url     : https://prove2.me/submissions/0cae141f-a890-4b75-82ff-5fc873efa169

import Mathlib
import Definitions.hex_e7.hex_67.Def_BraidsLinksMCG_ArtinBraidGroup
import Definitions.hex_d8.hex_29.Def_BraidsLinksMCG_ArtinEndo

open BraidsLinksMCG

namespace P2M_braid


noncomputable def expSum {β : Type*} [DecidableEq β] (c : β) : FreeGroup β →* Multiplicative ℤ :=
  FreeGroup.lift fun x => if x = c then Multiplicative.ofAdd 1 else 1

lemma of_comm_of_eq {ι : Type*} (i j : ι)
    (h : FreeGroup.of i * FreeGroup.of j = FreeGroup.of j * FreeGroup.of i) : i = j := by
  classical
  by_contra hij
  let f : FreeGroup ι →* Equiv.Perm (Fin 3) :=
    FreeGroup.lift fun k => if k = i then Equiv.swap 0 1 else if k = j then Equiv.swap 1 2 else 1
  have key : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ≠ Equiv.swap 1 2 * Equiv.swap 0 1 := by
    decide
  apply key
  have := congrArg f h
  simpa [f, hij, Ne.symm hij] using this

theorem centralizer_zpowers {β : Type} [DecidableEq β] (u : FreeGroup β) (c : β)
    (hc : expSum c u = Multiplicative.ofAdd 1) (g : FreeGroup β) (hg : g * u = u * g) :
    g ∈ Subgroup.zpowers u := by
  classical
  set H := Subgroup.closure ({g, u} : Set (FreeGroup β)) with hH
  have hgH : g ∈ H := Subgroup.subset_closure (by simp)
  have huH : u ∈ H := Subgroup.subset_closure (by simp)
  have hk : ∀ x ∈ ({g, u} : Set (FreeGroup β)), ∀ y ∈ ({g, u} : Set (FreeGroup β)),
      x * y = y * x := by
    intro x hx y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | rfl | exact hg | exact hg.symm
  letI : CommGroup H := Subgroup.closureCommGroupOfComm hk
  let e := IsFreeGroup.toFreeGroup H
  have hcommF : ∀ a b : FreeGroup (IsFreeGroup.Generators H), a * b = b * a := by
    intro a b
    apply e.symm.injective
    rw [map_mul, map_mul]
    exact mul_comm _ _
  have hsub : ∀ i j : IsFreeGroup.Generators H, i = j :=
    fun i j => of_comm_of_eq i j (hcommF _ _)
  have hu1 : u ≠ 1 := by
    rintro rfl
    rw [map_one] at hc
    exact absurd hc (by decide)
  have hne : Nonempty (IsFreeGroup.Generators H) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    apply hu1
    have h1 : e ⟨u, huH⟩ = 1 := by
      generalize e ⟨u, huH⟩ = y
      induction y using FreeGroup.induction_on with
      | C1 => rfl
      | of x => exact (IsEmpty.false x).elim
      | inv_of x _ => exact (IsEmpty.false x).elim
      | mul x y hx hy => rw [hx, hy, one_mul]
    have h2 : (⟨u, huH⟩ : H) = 1 := e.injective (h1.trans (map_one e).symm)
    exact congrArg Subtype.val h2
  obtain ⟨i₀⟩ := hne
  have hall : ∀ y : FreeGroup (IsFreeGroup.Generators H),
      y ∈ Subgroup.zpowers (FreeGroup.of i₀) := by
    intro y
    induction y using FreeGroup.induction_on with
    | C1 => exact one_mem _
    | of x => rw [hsub x i₀]; exact Subgroup.mem_zpowers _
    | inv_of x _ => rw [hsub x i₀]; exact inv_mem (Subgroup.mem_zpowers _)
    | mul x y hx hy => exact mul_mem hx hy
  set h : FreeGroup β := ((e.symm (FreeGroup.of i₀) : H) : FreeGroup β) with hh
  have hpow : ∀ x (hx : x ∈ H), ∃ k : ℤ, x = h ^ k := by
    intro x hx
    obtain ⟨k, hk⟩ := hall (e ⟨x, hx⟩)
    dsimp only at hk
    refine ⟨k, ?_⟩
    have h3 : e.symm (FreeGroup.of i₀ ^ k) = (⟨x, hx⟩ : H) := by
      rw [hk]; simp
    rw [map_zpow] at h3
    have h4 := congrArg Subtype.val h3
    simp only [SubgroupClass.coe_zpow] at h4
    rw [hh]; exact h4.symm
  obtain ⟨m, hm⟩ := hpow u huH
  obtain ⟨l, hl⟩ := hpow g hgH
  have hmul : m * Multiplicative.toAdd (expSum c h) = 1 := by
    have h5 := congrArg (fun x => Multiplicative.toAdd (expSum c x)) hm
    simp only [hc, map_zpow, toAdd_zpow, toAdd_ofAdd, smul_eq_mul] at h5
    exact h5.symm
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hmul with h1 | h1
  · rw [h1, zpow_one] at hm
    rw [hl, ← hm]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers u) l
  · rw [h1] at hm
    have : h = u⁻¹ := by rw [hm]; group
    rw [hl, this]
    exact Subgroup.zpow_mem _ (inv_mem (Subgroup.mem_zpowers u)) l



open Monoid in
theorem fix_subset {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, DecidableEq (G i)]
    (φ : ∀ i, G i →* G i) (hφ : ∀ i, Function.Injective (φ i)) (g : CoprodI G)
    (hg : CoprodI.lift (fun i => (CoprodI.of : G i →* CoprodI G).comp (φ i)) g = g) :
    g ∈ Subgroup.closure (⋃ i, (CoprodI.of : G i →* CoprodI G) '' {m | φ i m = m}) := by
  set w := CoprodI.Word.equiv g with hw_def
  have hw : w.prod = g := CoprodI.Word.equiv.symm_apply_apply g
  let f : (Σ i, G i) → (Σ i, G i) := fun l => ⟨l.1, φ l.1 l.2⟩
  let w' : CoprodI.Word G :=
    { toList := w.toList.map f
      ne_one := by
        intro l hl
        obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
        intro h
        apply w.ne_one l0 hl0
        apply hφ l0.1
        simpa [f] using h
      chain_ne := by
        rw [List.isChain_map]
        exact w.chain_ne }
  have hprod : w'.prod = CoprodI.lift (fun i => (CoprodI.of : G i →* CoprodI G).comp (φ i))
      w.prod := by
    simp only [CoprodI.Word.prod, w', List.map_map, map_list_prod]
    congr 1
  have hw' : w' = w := by
    apply CoprodI.Word.equiv.symm.injective
    show w'.prod = w.prod
    rw [hprod, hw, hg]
  have hfixl : ∀ l ∈ w.toList, φ l.1 l.2 = l.2 := by
    have h1 : w.toList.map f = w.toList := congrArg CoprodI.Word.toList hw'
    intro l hl
    have h2 : f l = l := by
      have key : ∀ L : List (Σ i, G i), L.map f = L → ∀ x ∈ L, f x = x := by
        intro L
        induction L with
        | nil => intro _ x hx; simp at hx
        | cons a L ih =>
          intro hL x hx
          simp only [List.map_cons, List.cons.injEq] at hL
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hL.1
          · exact ih hL.2 x hx
      exact key _ h1 l hl
    have h3 := (Sigma.ext_iff.mp h2).2
    exact eq_of_heq h3
  rw [← hw]
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
  apply Subgroup.subset_closure
  exact Set.mem_iUnion.mpr ⟨l.1, l.2, hfixl l hl, rfl⟩

section FixPC

variable {α : Type} (p : α → Bool)

abbrev Fac (b : Bool) := FreeGroup {a : α // p a = b}

noncomputable def toCo : FreeGroup α →* Monoid.CoprodI (Fac p) :=
  FreeGroup.lift fun a => Monoid.CoprodI.of (i := p a) (FreeGroup.of ⟨a, rfl⟩)

noncomputable def fromCo : Monoid.CoprodI (Fac p) →* FreeGroup α :=
  Monoid.CoprodI.lift fun _ => FreeGroup.map Subtype.val

lemma toCo_of (a : α) (b : Bool) (h : p a = b) :
    toCo p (FreeGroup.of a) = Monoid.CoprodI.of (i := b) (FreeGroup.of ⟨a, h⟩) := by
  subst h; simp [toCo]

lemma fromCo_toCo (g : FreeGroup α) : fromCo p (toCo p g) = g := by
  have : (fromCo p).comp (toCo p) = MonoidHom.id _ := by
    ext a
    simp [toCo, fromCo]
  exact DFunLike.congr_fun this g

lemma toCo_map (b : Bool) (m : Fac p b) :
    toCo p (FreeGroup.map Subtype.val m) = Monoid.CoprodI.of (M := Fac p) (i := b) m := by
  have : (toCo p).comp (FreeGroup.map Subtype.val) = (Monoid.CoprodI.of (M := Fac p) (i := b)) := by
    ext ⟨a, ha⟩
    simp [toCo_of p a b ha]
  exact DFunLike.congr_fun this m

/-- Partial conjugation by `U` of the generators `a` with `p a = true`. -/
noncomputable def pconj (U : FreeGroup α) : FreeGroup α →* FreeGroup α :=
  FreeGroup.lift fun a => if p a then U * FreeGroup.of a * U⁻¹ else FreeGroup.of a

theorem fixPC (u : Fac p true) (hu : ∀ m : Fac p true, m * u = u * m → m ∈ Subgroup.zpowers u)
    (g : FreeGroup α) (hg : pconj p (FreeGroup.map Subtype.val u) g = g) :
    g ∈ Subgroup.closure (insert (FreeGroup.map Subtype.val u)
      (FreeGroup.of '' {a | p a = false})) := by
  classical
  let φ : ∀ b, Fac p b →* Fac p b := fun b =>
    Bool.rec (motive := fun b => Fac p b →* Fac p b) (MonoidHom.id _)
      (MulAut.conj u).toMonoidHom b
  have hφinj : ∀ b, Function.Injective (φ b) := by
    intro b; cases b
    · exact fun x y h => h
    · exact (MulAut.conj u).injective
  let Φ := Monoid.CoprodI.lift fun b => (Monoid.CoprodI.of (M := Fac p)).comp (φ b)
  have hcomm : Φ.comp (toCo p) = (toCo p).comp (pconj p (FreeGroup.map Subtype.val u)) := by
    ext a
    simp only [MonoidHom.comp_apply, pconj, FreeGroup.lift_apply_of]
    cases hpa : p a
    · simp only [Bool.false_eq_true, if_false]
      rw [toCo_of p a false hpa]
      simp [Φ, φ]
    · simp only [if_true, map_mul, map_inv, toCo_map]
      rw [toCo_of p a true hpa]
      simp [Φ, φ]
  have hfix : Φ (toCo p g) = toCo p g := by
    have := DFunLike.congr_fun hcomm g
    simp only [MonoidHom.comp_apply] at this
    rw [this, hg]
  have hmem := fix_subset φ hφinj _ hfix
  rw [← fromCo_toCo p g]
  have hle : Subgroup.closure (⋃ b, (Monoid.CoprodI.of : Fac p b →* Monoid.CoprodI (Fac p)) ''
      {m | φ b m = m}) ≤ (Subgroup.closure (insert (FreeGroup.map Subtype.val u)
      (FreeGroup.of '' {a | p a = false}))).comap (fromCo p) := by
    rw [Subgroup.closure_le]
    intro x hx
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hx
    obtain ⟨m, hm, rfl⟩ := hb
    simp only [Set.mem_ofPred_eq] at hm
    simp only [SetLike.mem_coe, Subgroup.mem_comap, fromCo, Monoid.CoprodI.lift_of]
    cases b
    · -- m in the `false` factor: its image lies in the closure of the `false` generators
      have : FreeGroup.map Subtype.val m ∈ Subgroup.closure
          (FreeGroup.of '' {a | p a = false}) := by
        clear hx hm
        induction m using FreeGroup.induction_on with
        | C1 => simp
        | of x =>
          apply Subgroup.subset_closure
          exact ⟨x.1, x.2, rfl⟩
        | inv_of x hx => simpa using inv_mem hx
        | mul x y hx hy => simpa using mul_mem hx hy
      exact Subgroup.closure_mono (Set.subset_insert _ _) this
    · -- m in the `true` factor, fixed by conjugation by `u`
      have hm' : m * u = u * m := by
        have : u * m * u⁻¹ = m := hm
        calc m * u = (u * m * u⁻¹) * u := by rw [this]
          _ = u * m := by group
      obtain ⟨k, rfl⟩ := hu m hm'
      simp only [map_zpow]
      exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_insert _ _)) k
  exact hle hmem

end FixPC



open FreeGroup

lemma toWord_map_inj {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β)
    (hf : Function.Injective f) (g : FreeGroup α) :
    toWord (FreeGroup.map f g) = (toWord g).map (fun x => (f x.1, x.2)) := by
  conv_lhs => rw [← mk_toWord (x := g)]
  rw [map.mk, toWord_mk]
  apply IsReduced.reduce_eq
  unfold FreeGroup.IsReduced
  rw [List.isChain_map]
  exact (isReduced_toWord (x := g)).imp (fun a b h hab => h (hf hab))

/-- Predicate "not an `a`-letter" on letters over `Fin 3`. -/
def pA (x : Fin 3 × Bool) : Bool := decide (x.1 ≠ 0)

/-- The part of the reduced word starting at the first `a`-letter. -/
noncomputable def tl (g : FreeGroup (Fin 3)) : List (Fin 3 × Bool) := (toWord g).dropWhile pA

lemma tl_of_mul (x : Fin 3) (hx : x ≠ 0) (g : FreeGroup (Fin 3)) : tl (of x * g) = tl g := by
  unfold tl
  rw [toWord_mul, toWord_of, List.singleton_append, reduce.cons, reduce_toWord]
  rcases h : toWord g with _ | ⟨hd, t⟩
  · simp [pA, hx]
  · simp only
    split_ifs with hc
    · rw [List.dropWhile_cons_of_pos (by simp [pA, ← hc.1, hx])]
    · rw [List.dropWhile_cons_of_pos (by simp [pA, hx])]

lemma tl_mul_of_mem {h : FreeGroup (Fin 3)}
    (hh : h ∈ Subgroup.closure ({of 1, of 2} : Set (FreeGroup (Fin 3))))
    (g : FreeGroup (Fin 3)) : tl (h * g) = tl g := by
  induction hh using Subgroup.closure_induction generalizing g with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact tl_of_mul 1 (by decide) g
    · exact tl_of_mul 2 (by decide) g
  | one => simp
  | mul x y _ _ ihx ihy => rw [mul_assoc, ihx, ihy]
  | inv x _ ih =>
    have := ih (x⁻¹ * g)
    rw [mul_inv_cancel_left] at this
    exact this.symm

/-- The substitution `a ↦ a⁻¹ d`, `b ↦ b` from `F(a,b)` to `F(a,b,d)`. -/
noncomputable def θ : FreeGroup (Fin 2) →* FreeGroup (Fin 3) :=
  FreeGroup.lift ![(of 0)⁻¹ * of 2, of 1]

/-- Letterwise image of the substitution `θ`. -/
def img (x : Fin 2 × Bool) : List (Fin 3 × Bool) :=
  if x.1 = 0 then (if x.2 then [(0, false), (2, true)] else [(2, false), (0, true)])
  else [(1, x.2)]

lemma mk_img (x : Fin 2 × Bool) : mk (img x) = θ (mk [x]) := by
  rcases x with ⟨i, e⟩
  fin_cases i <;> cases e <;> rfl

lemma mk_flatMap_img (L : List (Fin 2 × Bool)) : mk (L.flatMap img) = θ (mk L) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.flatMap_cons, ← mul_mk, ih, mk_img, ← _root_.map_mul, mul_mk, List.singleton_append]

lemma img_pair (x y : Fin 2 × Bool) (h : x.1 = y.1 → x.2 = y.2) :
    IsReduced (img x ++ img y) := by
  revert x y
  unfold FreeGroup.IsReduced
  decide

lemma img_ne_nil (x : Fin 2 × Bool) : img x ≠ [] := by
  unfold img; split_ifs <;> simp

lemma img_single (x : Fin 2 × Bool) : IsReduced (img x) := by
  revert x
  unfold FreeGroup.IsReduced
  decide

lemma isReduced_flatMap_img : ∀ L : List (Fin 2 × Bool), IsReduced L →
    IsReduced (L.flatMap img)
  | [], _ => IsReduced.nil
  | [x], _ => by simpa using img_single x
  | x :: y :: L, h => by
    rw [isReduced_cons_cons] at h
    have ih := isReduced_flatMap_img (y :: L) h.2
    rw [List.flatMap_cons] at ih
    rw [List.flatMap_cons, List.flatMap_cons, ← List.append_assoc]
    exact IsReduced.append_overlap (img_pair x y h.1) ih (img_ne_nil y)

lemma toWord_θ (V : FreeGroup (Fin 2)) : toWord (θ V) = (toWord V).flatMap img := by
  conv_lhs => rw [← mk_toWord (x := V)]
  rw [← mk_flatMap_img, toWord_mk]
  exact IsReduced.reduce_eq (isReduced_flatMap_img _ isReduced_toWord)


/-- `castSucc` on letters. -/
def cL (x : Fin 2 × Bool) : Fin 3 × Bool := (Fin.castSucc x.1, x.2)

lemma cL_inj : Function.Injective cL := by
  intro x y h
  simp only [cL, Prod.mk.injEq] at h
  exact Prod.ext (Fin.castSucc_injective _ h.1) h.2

/-- Predicate "not an `a`-letter" on letters over `Fin 2`. -/
def qA (x : Fin 2 × Bool) : Bool := decide (x.1 ≠ 0)

lemma pA_cL : ∀ x, pA (cL x) = qA x := by decide

lemma img_of_qA : ∀ x, qA x = true → img x = [cL x] := by decide

lemma cL_ne_two : ∀ x e, cL x ≠ ((2 : Fin 3), e) := by decide

lemma img_two : ∀ x, qA x = false → ∃ e, ((2 : Fin 3), e) ∈ img x := by decide

lemma split_first {γ : Type*} (q : γ → Bool) : ∀ L : List γ,
    (∀ x ∈ L, q x = true) ∨ ∃ P y R, L = P ++ y :: R ∧ (∀ x ∈ P, q x = true) ∧ q y = false
  | [] => Or.inl (by simp)
  | z :: L => by
    cases hz : q z
    · exact Or.inr ⟨[], z, L, rfl, by simp, hz⟩
    · rcases split_first q L with h | ⟨P, y, R, rfl, hP, hy⟩
      · left
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hz
        · exact h x hx
      · right
        refine ⟨z :: P, y, R, rfl, ?_, hy⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hz
        · exact hP x hx

lemma split_unique {γ : Type*} (q : γ → Bool) : ∀ (P P' : List γ) (y y' : γ) (R R' : List γ),
    P ++ y :: R = P' ++ y' :: R' → (∀ x ∈ P, q x = true) → (∀ x ∈ P', q x = true) →
    q y = false → q y' = false → P = P'
  | [], [], _, _, _, _, _, _, _, _, _ => rfl
  | [], z :: P', y, y', R, R', h, _, hP', hy, _ => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have := hP' z (by simp)
      rw [← h.1, hy] at this
      exact absurd this (by simp)
  | z :: P, [], y, y', R, R', h, hP, _, _, hy' => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have := hP z (by simp)
      rw [h.1, hy'] at this
      exact absurd this (by simp)
  | z :: P, z' :: P', y, y', R, R', h, hP, hP', hy, hy' => by
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have := split_unique q P P' y y' R R' h2 (fun x hx => hP x (by simp [hx]))
        (fun x hx => hP' x (by simp [hx])) hy hy'
      rw [h1, this]

lemma flatMap_img_eq (X : List (Fin 2 × Bool)) (hX : ∀ x ∈ X, qA x = true) :
    X.flatMap img = X.map cL := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    rw [List.flatMap_cons, List.map_cons, img_of_qA x (hX x (by simp)),
      ih (fun y hy => hX y (by simp [hy]))]
    rfl

lemma mem_invRev {x : Fin 2 × Bool} {L : List (Fin 2 × Bool)} (h : x ∈ L) :
    ((x.1, !x.2) : Fin 2 × Bool) ∈ invRev L := by
  simp only [invRev, List.mem_reverse, List.mem_map]
  exact ⟨x, h, rfl⟩

lemma qA_invRev {X : List (Fin 2 × Bool)} (hX : ∀ x ∈ X, qA x = true) :
    ∀ x ∈ invRev X, qA x = true := by
  intro x hx
  simp only [invRev, List.mem_reverse, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  simpa [qA] using hX y hy

lemma list_key (L : List (Fin 2 × Bool))
    (h : (L.map cL).dropWhile pA = ((invRev L).flatMap img).dropWhile pA) :
    (∀ x ∈ L, qA x = true) ∨ ∃ X : List (Fin 2 × Bool), (∀ x ∈ X, qA x = true) ∧
      L = X ++ (0, true) :: invRev X := by
  rcases split_first qA L with hL | ⟨P, y, R, rfl, hP, hy⟩
  · exact Or.inl hL
  right
  have hy0 : y.1 = 0 := by simpa [qA] using hy
  rcases split_first qA (invRev (P ++ y :: R)) with hL' | ⟨S', y', X', hdec, hS', hy'⟩
  · exfalso
    have := hL' _ (mem_invRev (x := y) (by simp))
    simp [qA, hy0] at this
  have hy'0 : y'.1 = 0 := by simpa [qA] using hy'
  have hlhs : ((P ++ y :: R).map cL).dropWhile pA = cL y :: R.map cL := by
    rw [List.map_append, List.map_cons, List.dropWhile_append_of_pos, List.dropWhile_cons_of_neg]
    · rw [pA_cL, hy]; simp
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      rw [pA_cL]; exact hP b hb
  have hS'img : ∀ a ∈ S'.flatMap img, pA a = true := by
    intro a ha
    obtain ⟨b, hb, hab⟩ := List.mem_flatMap.mp ha
    rw [img_of_qA b (hS' b hb), List.mem_singleton] at hab
    rw [hab, pA_cL]; exact hS' b hb
  rw [hlhs, hdec, List.flatMap_append, List.flatMap_cons, List.dropWhile_append_of_pos hS'img] at h
  obtain ⟨y'1, g'⟩ := y'
  simp only at hy'0
  subst hy'0
  have hR : ∀ e, ((2 : Fin 3), e) ∉ R.map cL := by
    intro e he
    obtain ⟨b, _, hb⟩ := List.mem_map.mp he
    exact cL_ne_two b e hb
  cases g'
  · -- `y' = a⁻¹`: its image is `d⁻¹ a`
    have himg : img (0, false) = [(2, false), (0, true)] := rfl
    rw [himg, List.cons_append, List.dropWhile_cons_of_pos (by decide), List.cons_append,
      List.dropWhile_cons_of_neg (by decide)] at h
    simp only [List.cons.injEq] at h
    obtain ⟨hy1, hR2⟩ := h
    have hyeq : y = (0, true) := by
      apply cL_inj; rw [hy1]; rfl
    subst hyeq
    have hX' : ∀ x ∈ X', qA x = true := by
      intro x hx
      by_contra hcon
      rw [Bool.not_eq_true] at hcon
      obtain ⟨e, he⟩ := img_two x hcon
      apply hR e
      rw [hR2]
      exact List.mem_flatMap.mpr ⟨x, hx, he⟩
    rw [flatMap_img_eq X' hX'] at hR2
    have hRX : R = X' := List.map_injective_iff.mpr cL_inj hR2
    have hL2 : P ++ (0, true) :: R = invRev X' ++ (0, true) :: invRev S' := by
      rw [← invRev_invRev (L₁ := P ++ (0, true) :: R), hdec, invRev_append, invRev_cons]
      simp [invRev]
    have hPX := split_unique qA P (invRev X') (0, true) (0, true) R (invRev S') hL2 hP
      (qA_invRev hX') (by decide) (by decide)
    refine ⟨P, hP, ?_⟩
    rw [hPX, invRev_invRev, hRX]
  · -- `y' = a`: its image `a⁻¹ d` produces a `d` right after the first `a`
    have himg : img (0, true) = [(0, false), (2, true)] := rfl
    rw [himg, List.cons_append, List.dropWhile_cons_of_neg (by decide)] at h
    simp only [List.cons.injEq] at h
    exfalso
    apply hR true
    rw [h.2]
    simp


lemma mk_of_qA : ∀ X : List (Fin 2 × Bool), (∀ x ∈ X, qA x = true) →
    ∃ k : ℤ, mk X = (of 1 : FreeGroup (Fin 2)) ^ k
  | [], _ => ⟨0, by rw [zpow_zero]; rfl⟩
  | x :: X, h => by
    obtain ⟨k, hk⟩ := mk_of_qA X (fun y hy => h y (by simp [hy]))
    have hx : x.1 = 1 := by
      have := h x (by simp)
      revert this
      rcases x with ⟨i, e⟩
      fin_cases i <;> simp [qA]
    rcases x with ⟨i, e⟩
    simp only at hx
    subst hx
    cases e
    · refine ⟨-1 + k, ?_⟩
      rw [← List.singleton_append, ← mul_mk, hk, zpow_add, zpow_neg_one]
      rfl
    · refine ⟨1 + k, ?_⟩
      rw [← List.singleton_append, ← mul_mk, hk, zpow_add, zpow_one]
      rfl

theorem lemmaD (W : FreeGroup (Fin 2))
    (h : FreeGroup.map Fin.castSucc W * θ W ∈
      Subgroup.closure ({of 1, of 2} : Set (FreeGroup (Fin 3)))) :
    (∃ k : ℤ, W = of 1 ^ k) ∨ ∃ k : ℤ, W = of 1 ^ k * of 0 * (of 1 ^ k)⁻¹ := by
  have h2 : tl (FreeGroup.map Fin.castSucc W) = tl (θ W⁻¹) := by
    calc tl (FreeGroup.map Fin.castSucc W)
        = tl ((FreeGroup.map Fin.castSucc W * θ W) * θ W⁻¹) := by
          rw [_root_.map_inv, mul_inv_cancel_right]
      _ = tl (θ W⁻¹) := tl_mul_of_mem h _
  unfold tl at h2
  rw [toWord_map_inj _ (Fin.castSucc_injective 2), toWord_θ, toWord_inv] at h2
  rcases list_key (toWord W) h2 with hL | ⟨X, hX, hL⟩
  · left
    obtain ⟨k, hk⟩ := mk_of_qA _ hL
    exact ⟨k, by rw [← hk, mk_toWord]⟩
  · right
    obtain ⟨k, hk⟩ := mk_of_qA X hX
    refine ⟨k, ?_⟩
    rw [← hk]
    calc W = mk (toWord W) := mk_toWord.symm
      _ = mk (X ++ (0, true) :: invRev X) := by rw [hL]
      _ = mk X * of 0 * (mk X)⁻¹ := by
        rw [inv_mk, ← List.singleton_append, ← mul_mk, ← mul_mk, mul_assoc]
        rfl


section Braid

open BraidsLinksMCG FreeGroup

variable {n : ℕ}

/-- The generator with natural-number index `m` (or `1` if out of range). -/
noncomputable def X (n : ℕ) (m : ℕ) : FreeGroup (Fin n) := if h : m < n then of ⟨m, h⟩ else 1

/-- Partial products `Z m = x_0 ⋯ x_{m-1}`. -/
noncomputable def Z (n : ℕ) : ℕ → FreeGroup (Fin n)
  | 0 => 1
  | m + 1 => Z n m * X n m

lemma X_of (j : Fin n) : X n j.val = of j := by simp [X]

lemma ofFn_prod_X (m : ℕ) : (List.ofFn fun j : Fin m => X n j.val).prod = Z n m := by
  induction m with
  | zero => simp [Z]
  | succ m ih =>
    rw [List.ofFn_succ', List.prod_concat]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    rfl

lemma freeWordProd_eq : freeWordProd n = Z n n := by
  rw [freeWordProd, ← ofFn_prod_X n]
  simp only [X_of]

lemma artin_X (i : Fin (n-1)) (m : ℕ) : artinEndo n i (X n m) =
    if m = i.val then X n i.val * X n (i.val+1) * (X n i.val)⁻¹
    else if m = i.val + 1 then X n i.val else X n m := by
  have hi : i.val + 1 < n := by have := i.isLt; omega
  have hi' : i.val < n := by omega
  by_cases hm : m < n
  · have e1 : X n i.val = of (strandIdx i) := by simp [X, hi', strandIdx]
    have e2 : X n (i.val + 1) = of (strandIdxSucc i) := by simp [X, hi, strandIdxSucc]
    rw [e1, e2]
    have h1 : ((⟨m, hm⟩ : Fin n) = strandIdx i) ↔ m = i.val := by simp [strandIdx, Fin.ext_iff]
    have h2 : ((⟨m, hm⟩ : Fin n) = strandIdxSucc i) ↔ m = i.val + 1 := by
      simp [strandIdxSucc, Fin.ext_iff]
    simp only [X, dif_pos hm, artinEndo, lift_apply_of, h1, h2]
  · have h1 : m ≠ i.val := by omega
    have h2 : m ≠ i.val + 1 := by omega
    simp [X, hm, h1, h2]

lemma artin_Z_le (i : Fin (n-1)) : ∀ m, m ≤ i.val → artinEndo n i (Z n m) = Z n m
  | 0, _ => by simp [Z]
  | m + 1, h => by
    rw [Z, _root_.map_mul, artin_Z_le i m (by omega), artin_X, if_neg (by omega), if_neg (by omega)]

lemma artin_Z_two (i : Fin (n-1)) : artinEndo n i (Z n (i.val + 2)) = Z n (i.val + 2) := by
  rw [show i.val + 2 = i.val + 1 + 1 from rfl, Z, Z, _root_.map_mul, _root_.map_mul, artin_Z_le i i.val le_rfl,
    artin_X, artin_X, if_pos rfl, if_neg (by omega), if_pos rfl]
  group

lemma artin_Z_ge (i : Fin (n-1)) (m : ℕ) (hm : i.val + 2 ≤ m) :
    artinEndo n i (Z n m) = Z n m := by
  induction m, hm using Nat.le_induction with
  | base => exact artin_Z_two i
  | succ m hm ih => rw [Z, _root_.map_mul, ih, artin_X, if_neg (by omega), if_neg (by omega)]

lemma artin_Δ (i : Fin (n-1)) : artinEndo n i (Z n n) = Z n n :=
  artin_Z_ge i n (by have := i.isLt; omega)

lemma strand_ne (i : Fin (n-1)) : strandIdx i ≠ strandIdxSucc i := by
  simp [strandIdx, strandIdxSucc, Fin.ext_iff]

lemma artin_inj (i : Fin (n-1)) : Function.Injective (artinEndo n i) := by
  have hab := strand_ne i
  let τ : FreeGroup (Fin n) →* FreeGroup (Fin n) := FreeGroup.lift fun j =>
    if j = strandIdx i then of (strandIdxSucc i)
    else if j = strandIdxSucc i then (of (strandIdxSucc i))⁻¹ * of (strandIdx i) *
      of (strandIdxSucc i)
    else of j
  have hτ : τ.comp (artinEndo n i) = MonoidHom.id _ := by
    ext j
    simp only [MonoidHom.comp_apply, artinEndo, lift_apply_of, MonoidHom.id_apply]
    by_cases ha : j = strandIdx i
    · subst ha; simp [τ, Ne.symm hab]; group
    · by_cases hb : j = strandIdxSucc i
      · subst hb; simp [τ, ha]
      · simp [τ, ha, hb]
  intro x y hxy
  have h1 := DFunLike.congr_fun hτ x
  have h2 := DFunLike.congr_fun hτ y
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply] at h1 h2
  rw [← h1, ← h2, hxy]

/-- The two strands moved by `σ_i`. -/
def pp (i : Fin (n-1)) (j : Fin n) : Bool := decide (j = strandIdx i ∨ j = strandIdxSucc i)

lemma artin_sq (i : Fin (n-1)) : (artinEndo n i).comp (artinEndo n i) =
    pconj (pp i) (of (strandIdx i) * of (strandIdxSucc i)) := by
  have hab := strand_ne i
  ext j
  simp only [MonoidHom.comp_apply, artinEndo, lift_apply_of, pconj, pp]
  by_cases ha : j = strandIdx i
  · subst ha; simp [hab, Ne.symm hab]; try group
  · by_cases hb : j = strandIdxSucc i
    · subst hb; simp [hab, Ne.symm hab]; try group
    · simp [ha, hb]

lemma fix_artin (i : Fin (n-1)) (g : FreeGroup (Fin n)) (hg : artinEndo n i g = g) :
    g ∈ Subgroup.closure (insert (of (strandIdx i) * of (strandIdxSucc i))
      (of '' {j | pp i j = false})) := by
  have hab := strand_ne i
  let ca : {j // pp i j = true} := ⟨strandIdx i, by simp [pp]⟩
  let cb : {j // pp i j = true} := ⟨strandIdxSucc i, by simp [pp]⟩
  let u : Fac (pp i) true := of ca * of cb
  have hu_map : FreeGroup.map Subtype.val u = of (strandIdx i) * of (strandIdxSucc i) := by
    simp [u, ca, cb]
  have hcb : cb ≠ ca := fun h => hab (congrArg Subtype.val h).symm
  have hexp : expSum ca u = Multiplicative.ofAdd 1 := by
    simp [u, expSum, hcb]
  have hg2 : pconj (pp i) (FreeGroup.map Subtype.val u) g = g := by
    rw [hu_map, ← artin_sq]
    simp [hg]
  have := fixPC (pp i) u (fun m hm => centralizer_zpowers u ca hexp m hm) g hg2
  rwa [hu_map] at this

end Braid


section Braid2

open BraidsLinksMCG FreeGroup

lemma letters_of_mem {α : Type} [DecidableEq α] {S : Set α} {g : FreeGroup α}
    (hg : g ∈ Subgroup.closure (of '' S)) : ∀ x ∈ toWord g, x.1 ∈ S := by
  have hle : Subgroup.closure (of '' S) ≤ (FreeGroup.map (Subtype.val : S → α)).range := by
    rw [Subgroup.closure_le]
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨of ⟨s, hs⟩, by simp⟩
  obtain ⟨h, rfl⟩ := hle hg
  rw [toWord_map_inj _ Subtype.val_injective]
  intro x hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  exact y.1.2

lemma mem_of_letters {α : Type} [DecidableEq α] {S : Set α} (g : FreeGroup α)
    (hg : ∀ x ∈ toWord g, x.1 ∈ S) : g ∈ Subgroup.closure (of '' S) := by
  have key : ∀ L : List (α × Bool), (∀ x ∈ L, x.1 ∈ S) → mk L ∈ Subgroup.closure (of '' S) := by
    intro L
    induction L with
    | nil => intro _; exact one_mem _
    | cons x L ih =>
      intro hL
      rw [← List.singleton_append, ← mul_mk]
      refine mul_mem ?_ (ih (fun y hy => hL y (by simp [hy])))
      have hx : of x.1 ∈ Subgroup.closure (of '' S) :=
        Subgroup.subset_closure ⟨x.1, hL x (by simp), rfl⟩
      rcases x with ⟨a, e⟩
      cases e
      · exact inv_mem hx
      · exact hx
  rw [← mk_toWord (x := g)]
  exact key _ hg

variable {n : ℕ}

lemma X_mem {S : Set (Fin n)} (m : ℕ) (hm : ∀ h : m < n, (⟨m, h⟩ : Fin n) ∈ S) :
    X n m ∈ Subgroup.closure (of '' S) := by
  unfold X
  split_ifs with h
  · exact Subgroup.subset_closure ⟨_, hm h, rfl⟩
  · exact one_mem _

/-- `x_0 ↦ x_0`, `x_j ↦ x_{j-1}⁻¹ x_j`. -/
noncomputable def Lam (n : ℕ) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift fun j => if j.val = 0 then of j else (X n (j.val - 1))⁻¹ * of j

/-- `x_j ↦ x_0 ⋯ x_j`. -/
noncomputable def Om (n : ℕ) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift fun j => Z n (j.val + 1)

lemma Om_X (m : ℕ) (hm : m < n) : Om n (X n m) = Z n (m + 1) := by
  simp [X, hm, Om]

lemma Om_Lam : (Om n).comp (Lam n) = MonoidHom.id _ := by
  ext j
  simp only [MonoidHom.comp_apply, Lam, lift_apply_of, MonoidHom.id_apply]
  split_ifs with hj
  · simp only [Om, lift_apply_of, hj, Z, one_mul]
    rw [← X_of j, hj]
  · rw [_root_.map_mul, _root_.map_inv, Om_X _ (by omega)]
    simp only [Om, lift_apply_of]
    rw [show j.val - 1 + 1 = j.val by omega, Z, inv_mul_cancel_left, X_of]

lemma Lam_C (i : Fin (n-1)) (hi : 1 ≤ i.val) :
    Subgroup.closure (insert (of (strandIdx i) * of (strandIdxSucc i))
      (of '' {j | pp i j = false}))
      ≤ (Subgroup.closure (of '' {j : Fin n | j.val ≠ i.val})).comap (Lam n) := by
  rw [Subgroup.closure_le]
  intro x hx
  simp only [SetLike.mem_coe, Subgroup.mem_comap]
  rcases hx with rfl | ⟨j, hj, rfl⟩
  · have e1 : Lam n (of (strandIdx i)) = (X n (i.val - 1))⁻¹ * of (strandIdx i) := by
      simp only [Lam, lift_apply_of, strandIdx]
      rw [if_neg (by omega)]
    have e2 : Lam n (of (strandIdxSucc i)) = (X n i.val)⁻¹ * of (strandIdxSucc i) := by
      simp only [Lam, lift_apply_of, strandIdxSucc]
      rw [if_neg (by omega)]
      rfl
    have e3 : X n i.val = of (strandIdx i) := by
      rw [← X_of (strandIdx i)]; rfl
    rw [_root_.map_mul, e1, e2, e3, mul_assoc, mul_inv_cancel_left]
    refine mul_mem (inv_mem (X_mem _ (fun h => by simp; omega))) ?_
    exact Subgroup.subset_closure ⟨_, by simp [strandIdxSucc], rfl⟩
  · simp only [Set.mem_setOf_eq, pp, decide_eq_false_iff_not, not_or] at hj
    have hj1 : j.val ≠ i.val := fun h => hj.1 (Fin.ext h)
    have hj2 : j.val ≠ i.val + 1 := fun h => hj.2 (Fin.ext h)
    simp only [Lam, lift_apply_of]
    split_ifs with h0
    · exact Subgroup.subset_closure ⟨j, hj1, rfl⟩
    · refine mul_mem (inv_mem (X_mem _ (fun h => by simp; omega))) ?_
      exact Subgroup.subset_closure ⟨j, hj1, rfl⟩

/-- `ι_m : a ↦ x_m, b ↦ Δ`. -/
noncomputable def ιm (n : ℕ) (m : ℕ) : FreeGroup (Fin 2) →* FreeGroup (Fin n) :=
  FreeGroup.lift ![X n m, Z n n]

theorem step_C (hn : 3 ≤ n) (g : FreeGroup (Fin n))
    (hg : ∀ i : Fin (n-1), 1 ≤ i.val → artinEndo n i g = g) : ∃ W, g = ιm n 0 W := by
  have hD : ∀ i : Fin (n-1), 1 ≤ i.val →
      Lam n g ∈ Subgroup.closure (of '' {j : Fin n | j.val ≠ i.val}) :=
    fun i hi => Lam_C i hi (fix_artin i g (hg i hi))
  have hlet : ∀ x ∈ toWord (Lam n g), x.1 ∈ {j : Fin n | j.val = 0 ∨ j.val = n - 1} := by
    intro x hx
    by_contra hcon
    simp only [Set.mem_setOf_eq, not_or] at hcon
    have h1 : x.1.val < n - 1 := by have := x.1.isLt; omega
    have := letters_of_mem (hD ⟨x.1.val, h1⟩ (by simp only; omega)) x hx
    simp at this
  have hmem := mem_of_letters _ hlet
  have hle : Subgroup.closure (of '' {j : Fin n | j.val = 0 ∨ j.val = n - 1}) ≤
      (ιm n 0).range.comap (Om n) := by
    rw [Subgroup.closure_le]
    rintro _ ⟨j, hj, rfl⟩
    simp only [SetLike.mem_coe, Subgroup.mem_comap, MonoidHom.mem_range]
    rcases hj with h | h
    · refine ⟨of 0, ?_⟩
      simp only [ιm, Om, lift_apply_of, h, Matrix.cons_val_zero, Z, one_mul]
    · refine ⟨of 1, ?_⟩
      simp only [ιm, Om, lift_apply_of, h, Matrix.cons_val_one]
      rw [show n - 1 + 1 = n by omega]
      rfl
  obtain ⟨W, hW⟩ := hle hmem
  refine ⟨W, ?_⟩
  rw [hW]
  exact (DFunLike.congr_fun Om_Lam g).symm

end Braid2


section Braid3

open BraidsLinksMCG FreeGroup

variable {n : ℕ}

lemma artin_ι (j : Fin (n-1)) : (artinEndo n j).comp (ιm n (j.val + 1)) = ιm n j.val := by
  ext t
  fin_cases t
  · simp [ιm, artin_X]
  · simp [ιm, artin_Δ]

theorem propagate (beta : MulAut (FreeGroup (Fin n)))
    (hcentral : ∀ i : Fin (n - 1), ∀ w, beta (artinEndo n i w) = artinEndo n i (beta w))
    (W : FreeGroup (Fin 2)) (h0 : beta (X n 0) = ιm n 0 W) :
    ∀ m, m < n → beta (X n m) = ιm n m W
  | 0, _ => h0
  | m + 1, hm => by
    have ih := propagate beta hcentral W h0 m (by omega)
    let j : Fin (n-1) := ⟨m, by omega⟩
    have hj : j.val = m := rfl
    apply artin_inj j
    have e1 : artinEndo n j (X n (m + 1)) = X n m := by
      rw [artin_X, if_neg (by omega), if_pos (by omega)]
    have e2 := DFunLike.congr_fun (artin_ι j) W
    simp only [MonoidHom.comp_apply, hj] at e2
    rw [← hcentral, e1, e2, ih]

/-- The retraction used to read off the constraint on `W`. -/
noncomputable def πm (n : ℕ) : FreeGroup (Fin n) →* FreeGroup (Fin 3) :=
  FreeGroup.lift fun j => if j.val = 0 then of 0 else if j.val = 1 then (of 0)⁻¹ * of 2
    else if j.val = 2 then (of 2)⁻¹ * of 1 else 1

lemma πm_X0 (hn : 3 ≤ n) : πm n (X n 0) = of 0 := by
  simp [πm, X, show 0 < n by omega]

lemma πm_X1 (hn : 3 ≤ n) : πm n (X n 1) = (of 0)⁻¹ * of 2 := by
  simp [πm, X, show 1 < n by omega]

lemma πm_X2 (hn : 3 ≤ n) : πm n (X n 2) = (of 2)⁻¹ * of 1 := by
  simp [πm, X, show 2 < n by omega]

lemma πm_X (m : ℕ) (hm : 3 ≤ m) : πm n (X n m) = 1 := by
  unfold X
  split_ifs with h
  · simp only [πm, lift_apply_of]
    have h0 : m ≠ 0 := by omega
    have h1 : m ≠ 1 := by omega
    have h2 : m ≠ 2 := by omega
    simp only [h0, h1, h2, ↓reduceIte]
  · simp

lemma πm_Z (hn : 3 ≤ n) (m : ℕ) (hm : 3 ≤ m) : πm n (Z n m) = of 1 := by
  induction m, hm using Nat.le_induction with
  | base =>
    show πm n (1 * X n 0 * X n 1 * X n 2) = of 1
    simp only [_root_.map_mul, _root_.map_one, one_mul, πm_X0 hn, πm_X1 hn, πm_X2 hn]
    group
  | succ m hm ih => rw [Z, _root_.map_mul, ih, πm_X m hm, mul_one]

lemma πm_ι0 (hn : 3 ≤ n) : (πm n).comp (ιm n 0) = FreeGroup.map Fin.castSucc := by
  ext t
  fin_cases t
  · simp [ιm, πm_X0 hn]
  · simp [ιm, πm_Z hn n hn]

lemma πm_ι1 (hn : 3 ≤ n) : (πm n).comp (ιm n 1) = θ := by
  ext t
  fin_cases t
  · simp [ιm, θ, πm_X1 hn]
  · simp [ιm, θ, πm_Z hn n hn]

lemma πm_C0 (hn : 3 ≤ n) (i0 : Fin (n-1)) (hi0 : i0.val = 0) :
    Subgroup.closure (insert (of (strandIdx i0) * of (strandIdxSucc i0))
      (of '' {j | pp i0 j = false}))
      ≤ (Subgroup.closure ({of 1, of 2} : Set (FreeGroup (Fin 3)))).comap (πm n) := by
  rw [Subgroup.closure_le]
  intro x hx
  simp only [SetLike.mem_coe, Subgroup.mem_comap]
  have h1 : of (1 : Fin 3) ∈ Subgroup.closure ({of 1, of 2} : Set (FreeGroup (Fin 3))) :=
    Subgroup.subset_closure (by simp)
  have h2 : of (2 : Fin 3) ∈ Subgroup.closure ({of 1, of 2} : Set (FreeGroup (Fin 3))) :=
    Subgroup.subset_closure (by simp)
  rcases hx with rfl | ⟨j, hj, rfl⟩
  · simp only [_root_.map_mul, πm, lift_apply_of, strandIdx, strandIdxSucc, hi0]
    simp only [↓reduceIte, zero_add, one_ne_zero]
    rw [mul_inv_cancel_left]
    exact h2
  · simp only [Set.mem_setOf_eq, pp, decide_eq_false_iff_not, not_or] at hj
    have hj1 : j.val ≠ 0 := fun h => hj.1 (Fin.ext (by simp [strandIdx, h, hi0]))
    have hj2 : j.val ≠ 1 := fun h => hj.2 (Fin.ext (by simp [strandIdxSucc, h, hi0]))
    simp only [πm, lift_apply_of, if_neg hj1, if_neg hj2]
    split_ifs
    · exact mul_mem (inv_mem h2) h1
    · exact one_mem _

theorem core (n : ℕ) (hn : 3 ≤ n) (beta : MulAut (FreeGroup (Fin n)))
    (hcentral : ∀ i : Fin (n - 1), ∀ w : FreeGroup (Fin n),
      beta (artinEndo n i w) = artinEndo n i (beta w)) :
    ∃ k : ℤ, ∀ j : Fin n,
      beta (of j) = (freeWordProd n) ^ k * of j * ((freeWordProd n) ^ k)⁻¹ := by
  have hfix0 : ∀ i : Fin (n-1), 1 ≤ i.val → artinEndo n i (beta (X n 0)) = beta (X n 0) := by
    intro i hi
    rw [← hcentral, artin_X, if_neg (by omega), if_neg (by omega)]
  obtain ⟨W, hW⟩ := step_C hn _ hfix0
  have hprop := propagate beta hcentral W hW
  let i0 : Fin (n-1) := ⟨0, by omega⟩
  have hi0 : i0.val = 0 := rfl
  have hfix01 : artinEndo n i0 (beta (X n 0 * X n 1)) = beta (X n 0 * X n 1) := by
    rw [← hcentral, _root_.map_mul, artin_X, artin_X, hi0]
    simp only [↓reduceIte, one_ne_zero, zero_add]
    congr 1
    group
  have hC := fix_artin i0 _ hfix01
  have hH := πm_C0 hn i0 hi0 hC
  rw [Subgroup.mem_comap, _root_.map_mul, hprop 0 (by omega), hprop 1 (by omega)] at hH
  have e : πm n (ιm n 0 W * ιm n 1 W) = FreeGroup.map Fin.castSucc W * θ W := by
    rw [_root_.map_mul, ← MonoidHom.comp_apply, πm_ι0 hn, ← MonoidHom.comp_apply, πm_ι1 hn]
  rw [e] at hH
  rcases lemmaD W hH with ⟨k, hk⟩ | ⟨k, hk⟩
  · exfalso
    have h01 : beta (X n 0) = beta (X n 1) := by
      rw [hprop 0 (by omega), hprop 1 (by omega), hk]
      simp [ιm]
    have h3 := beta.injective h01
    simp only [X, dif_pos (show 0 < n by omega), dif_pos (show 1 < n by omega)] at h3
    have h4 := FreeGroup.of_injective h3
    simp [Fin.ext_iff] at h4
  · refine ⟨k, fun j => ?_⟩
    rw [← X_of j, hprop j.val j.isLt, hk, freeWordProd_eq]
    simp [ιm]

end Braid3

end P2M_braid

open P2M_braid in
theorem solution
    (n : ℕ) (hn : 3 ≤ n)
    (beta : MulAut (FreeGroup (Fin n)))
    (hcentral : ∀ i : Fin (n - 1), ∀ w : FreeGroup (Fin n),
      beta (artinEndo n i w) = artinEndo n i (beta w))
    (hword : beta (freeWordProd n) = freeWordProd n)
    (hconj : ∃ mu : Equiv.Perm (Fin n), ∃ A : Fin n → FreeGroup (Fin n),
      ∀ j : Fin n,
        beta (FreeGroup.of j) =
          A j * FreeGroup.of (mu j) * (A j)⁻¹) :
    ∃ k : ℤ, ∀ j : Fin n,
      beta (FreeGroup.of j) =
        (freeWordProd n) ^ k * FreeGroup.of j *
          (freeWordProd n) ^ (-k) := by
  obtain ⟨k, hk⟩ := core n hn beta hcentral
  exact ⟨k, fun j => by rw [hk j, zpow_neg]⟩
