-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P22.corollary8
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T08:58:30.466484+00:00
-- url     : https://prove2.me/submissions/888a362c-10c9-4d92-be76-75f4cdf30dbc

import Theorems.hex_ea.hex_a2.Thm_QAlgorithms_Papers_Independent_Next46_P22_theorem8

/-! The proof of ordinary complete reducibility below is shared with the accepted proof
of the graded corollary. It uses the first Whitehead lemma via the trace Casimir. -/

namespace QAlgorithms.Papers.Independent.Next46.P22

open LieAlgebra LieSubmodule Module
open scoped BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable {F L M : Type*} [Field F] [CharZero F] [LieRing L] [LieAlgebra F L]
  [FiniteDimensional F L] [LieAlgebra.IsSemisimple F L]
  [AddCommGroup M] [Module F M] [LieRingModule L M] [LieModule F L M]
  [FiniteDimensional F M]

omit [CharZero F] [FiniteDimensional F L] in
private theorem derived_eq_top : derivedSeries F L 1 = ⊤ := by
  apply le_antisymm le_top
  rw [← IsSemisimple.sSup_atoms_eq_top (R := F) (L := L)]
  apply sSup_le
  intro I hI
  have hI' : IsAtom I := hI
  rw [← lie_eq_self_of_isAtom_of_nonabelian I hI'
    (IsSemisimple.non_abelian_of_isAtom I hI')]
  exact LieSubmodule.mono_lie le_top le_top

omit [FiniteDimensional F L] in
private theorem traceForm_nondegenerate_on_atom [LieModule.IsIrreducible F L M]
    (I : LieIdeal F L) (hI : IsAtom I) (hact : ¬ I ≤ LieModule.ker F L M) :
    (LieModule.traceForm F I M).Nondegenerate := by
  let : LieAlgebra.IsSimple F I := IsSemisimple.isSimple_of_isAtom I hI
  let B : LinearMap.BilinForm F I := LieModule.traceForm F I M
  have hBsym : B.IsSymm := by
    dsimp [B]
    exact LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm F I M)
  have hBne : B ≠ 0 := by
    intro hB
    have hder : derivedSeries F I 1 = ⊤ := by
      refine (LieAlgebra.IsSimple.eq_bot_or_eq_top _).resolve_left ?_
      exact fun h ↦ LieAlgebra.IsSimple.non_abelian (R := F) (L := I)
        ((LieSubmodule.lie_abelian_iff_lie_self_eq_bot (⊤ : LieIdeal F I)).mpr h
          |> (lie_abelian_iff_equiv_lie_abelian LieIdeal.topEquiv).mp)
    have hnil := LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero hB
    rw [hder] at hnil
    have : LieModule.IsNilpotent (⊤ : LieIdeal F I) M := hnil
    have : Nontrivial M := LieModule.nontrivial_of_isIrreducible F L M
    let N : LieSubmodule F L M :=
      { __ := (LieModule.maxTrivSubmodule F I M).toSubmodule
        lie_mem := by
          intro x m hm
          change ∀ i : I, ⁅i, ⁅x, m⁆⁆ = 0
          change ∀ i : I, ⁅i, m⁆ = 0 at hm
          intro i
          simp only [LieIdeal.coe_bracket_of_module] at hm ⊢
          have hc := hm (⟨⁅x, (i : L)⁆, I.lie_mem i.2⟩ : I)
          rw [lie_lie, hm, lie_zero, zero_sub, neg_eq_zero] at hc
          exact hc }
    have : Nontrivial (LieModule.maxTrivSubmodule F (⊤ : LieIdeal F I) M) :=
      LieModule.nontrivial_max_triv_of_isNilpotent F _ M
    have : Nontrivial N := by
      have hinj : Function.Injective
          (fun m : LieModule.maxTrivSubmodule F (⊤ : LieIdeal F I) M =>
            (⟨(m : M), fun i => m.2 ⟨i, LieSubmodule.mem_top i⟩⟩ : N)) :=
        fun _ _ h => Subtype.ext (congrArg (fun n : N => (n : M)) h)
      exact hinj.nontrivial
    have htop := N.eq_top_of_isIrreducible F L M
    apply hact
    intro i hi
    apply (LieModule.mem_ker F L M i).mpr
    intro m
    have hm : m ∈ N := by rw [htop]; exact LieSubmodule.mem_top m
    exact hm (⟨i, hi⟩ : I)
  let N := LieAlgebra.InvariantForm.orthogonal B (LieModule.traceForm_lieInvariant F I M)
    (⊤ : LieIdeal F I)
  have hN : N = ⊥ := by
    refine (LieAlgebra.IsSimple.eq_bot_or_eq_top N).resolve_right ?_
    intro h
    apply hBne
    ext x y
    have hy : y ∈ N := by rw [h]; exact LieSubmodule.mem_top y
    exact (LieAlgebra.InvariantForm.mem_orthogonal _ _ _ _).mp hy x (LieSubmodule.mem_top x)
  refine hBsym.isRefl.nondegenerate_iff_separatingLeft.mpr ?_
  intro x hx
  have hm : x ∈ N := (LieAlgebra.InvariantForm.mem_orthogonal _ _ _ _).mpr
    (fun y _ => (hBsym.eq y x).trans (hx y))
  rwa [hN, LieSubmodule.mem_bot] at hm

omit [CharZero F] [LieAlgebra.IsSemisimple F L] in
/-- Skew adjointness transposes the coefficients in a basis and its trace-dual basis. -/
private theorem dual_sum_neg (I : LieIdeal F L) {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup X] [Module F X] (b : Basis ι F I)
    {B : LinearMap.BilinForm F I} (hB : B.Nondegenerate) (hs : B.IsSymm)
    (x : L) (hskew : ∀ y z : I, B ⁅x, y⁆ z = -B y ⁅x, z⁆)
    (T : I →ₗ[F] I →ₗ[F] X) :
    (∑ i, T ⁅x, b i⁆ (B.dualBasis hB b i)) =
      -(∑ i, T (b i) ⁅x, B.dualBasis hB b i⁆) := by
  let d := B.dualBasis hB b
  change (∑ i, T ⁅x, b i⁆ (d i)) = -(∑ i, T (b i) ⁅x, d i⁆)
  have hcoord (i j : ι) : b.repr ⁅x, b i⁆ j = -d.repr ⁅x, d j⁆ i := by
    have hb (w : I) : B (d j) w = b.repr w j := by
      change B ((B.toDual hB).symm (b.dualBasis j)) w = _
      simp
    rw [← hb, show d.repr ⁅x, d j⁆ i = B ⁅x, d j⁆ (b i) from
      LinearMap.BilinForm.dualBasis_repr_apply hB b _ _, hskew, hs.eq (d j)]
    simp
  calc
    (∑ i, T ⁅x, b i⁆ (d i)) = ∑ i, ∑ j, (b.repr ⁅x, b i⁆ j) • T (b j) (d i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      calc
        T ⁅x, b i⁆ (d i) = T (∑ j, b.repr ⁅x, b i⁆ j • b j) (d i) := by rw [b.sum_repr]
        _ = _ := by simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    _ = ∑ j, ∑ i, (-(d.repr ⁅x, d j⁆ i)) • T (b j) (d i) := by
      rw [Finset.sum_comm]
      simp only [hcoord]
    _ = -(∑ j, T (b j) ⁅x, d j⁆) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [neg_smul, Finset.sum_neg_distrib, neg_inj]
      calc
        (∑ i, (d.repr ⁅x, d j⁆ i) • T (b j) (d i)) =
            T (b j) (∑ i, d.repr ⁅x, d j⁆ i • d i) := by simp only [map_sum, map_smul]
        _ = _ := by rw [d.sum_repr]

/-- The cocycle relation for the given Lie action on the coefficient module. -/
private def IsCocycle (c : L →ₗ[F] M) : Prop :=
  ∀ x y : L, c ⁅x, y⁆ = ⁅x, c y⁆ - ⁅y, c x⁆

private theorem cocycle_inner_irreducible [LieModule.IsIrreducible F L M]
    (c : L →ₗ[F] M) (hc : IsCocycle c) : ∃ m : M, ∀ x : L, c x = ⁅x, m⁆ := by
  classical
  by_cases hk : LieModule.ker F L M = ⊤
  · have hz (x : L) (m : M) : ⁅x, m⁆ = 0 :=
      (LieModule.mem_ker F L M x).mp (hk ▸ LieSubmodule.mem_top x) m
    refine ⟨0, fun x => ?_⟩
    rw [lie_zero, ← LinearMap.mem_ker]
    have hspan : (derivedSeries F L 1).toSubmodule ≤ c.ker := by
      rw [← LieIdeal.toLieSubalgebra_toSubmodule, coe_derivedSeries_one_eq, Submodule.span_le]
      rintro _ ⟨a, b, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hc, hz, hz, sub_zero]
    exact hspan (by rw [derived_eq_top, LieSubmodule.top_toSubmodule]; exact Submodule.mem_top)
  obtain ⟨I, hIa, hIact⟩ : ∃ I : LieIdeal F L, IsAtom I ∧ ¬ I ≤ LieModule.ker F L M := by
    by_contra! h
    apply hk
    rw [eq_top_iff, ← IsSemisimple.sSup_atoms_eq_top (R := F) (L := L)]
    exact sSup_le fun I hI => h I hI
  let b := Module.finBasis F I
  let B : LinearMap.BilinForm F I := LieModule.traceForm F I M
  have hB : B.Nondegenerate := traceForm_nondegenerate_on_atom I hIa hIact
  have hsym : B.IsSymm := by
    dsimp [B]
    exact LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm F I M)
  let d := B.dualBasis hB b
  have hskew (x : L) (y z : I) : B ⁅x, y⁆ z = -B y ⁅x, z⁆ := by
    change LieModule.traceForm F L M ⁅x, (y : L)⁆ (z : L) =
      -LieModule.traceForm F L M (y : L) ⁅x, (z : L)⁆
    exact LieModule.traceForm_apply_lie_apply' F L M x y z
  let rho : I →ₗ[F] Module.End F M := (LieModule.toEnd F I M).toLinearMap
  let C : Module.End F M := ∑ i, (rho (b i)).comp (rho (d i))
  have hC_apply (m : M) : C m = ∑ i, ⁅(b i : I), ⁅(d i : I), m⁆⁆ := by
    simp only [C, LinearMap.sum_apply, LinearMap.comp_apply]
    rfl
  have hJac (x : L) (y : I) (m : M) :
      ⁅x, ⁅y, m⁆⁆ = ⁅⁅x, y⁆, m⁆ + ⁅y, ⁅x, m⁆⁆ := by
    simp only [LieIdeal.coe_bracket_of_module, LieSubmodule.coe_bracket]
    exact leibniz_lie x (y : L) m
  have hcomm (x : L) (m : M) : ⁅x, C m⁆ = C ⁅x, m⁆ := by
    let T : I →ₗ[F] I →ₗ[F] M :=
      ((LinearMap.llcomp F I M M).flip ((LinearMap.applyₗ (R := F) (M₂ := M) m).comp rho)).comp rho
    have hh := dual_sum_neg I b hB hsym x (hskew x) T
    change (∑ i, ⁅⁅x, (b i : I)⁆, ⁅(d i : I), m⁆⁆) =
      -(∑ i, ⁅(b i : I), ⁅⁅x, (d i : I)⁆, m⁆⁆) at hh
    simp only [hC_apply, lie_sum]
    simp only [hJac x (b _) _, hJac x (d _) _, lie_add, Finset.sum_add_distrib]
    rw [hh, ← add_assoc, neg_add_cancel, zero_add]
  have hCne : C ≠ 0 := by
    have htr : LinearMap.trace F M C = (Module.finrank F I : F) := by
      simp only [C, map_sum]
      have hterm (i : Fin (Module.finrank F I)) :
          LinearMap.trace F M ((rho (b i)).comp (rho (d i))) = 1 := by
        change B (b i) (d i) = 1
        rw [LinearMap.BilinForm.apply_dualBasis_right hB hsym b, if_pos rfl]
      simp [hterm]
    have hnt : Nontrivial I := (LieSubmodule.nontrivial_iff_ne_bot F L L).mpr hIa.1
    intro h
    rw [h, map_zero, eq_comm, Nat.cast_eq_zero] at htr
    exact (Module.finrank_pos (R := F) (M := I)).ne' htr
  let C' : M →ₗ⁅F,L⁆ M := { C with map_lie' := fun {x m} => (hcomm x m).symm }
  have hinj : Function.Injective C := by
    change Function.Injective C'
    apply (LieModuleHom.ker_eq_bot C').mp
    refine (IsSimpleOrder.eq_bot_or_eq_top C'.ker).resolve_right ?_
    intro hh
    apply hCne
    ext m
    exact LieModuleHom.mem_ker.mp (show m ∈ C'.ker by rw [hh]; exact LieSubmodule.mem_top m)
  let m₀ : M := ∑ i, ⁅(b i : I), c (d i : I)⁆
  obtain ⟨m, hm⟩ := (LinearMap.injective_iff_surjective.mp hinj) m₀
  refine ⟨m, fun x => hinj ?_⟩
  rw [← hcomm, hm]
  let T : I →ₗ[F] I →ₗ[F] M :=
    ((LinearMap.llcomp F I M M).flip (c.comp I.incl.toLinearMap)).comp rho
  have hh := dual_sum_neg I b hB hsym x (hskew x) T
  change (∑ i, ⁅⁅x, (b i : I)⁆, c (d i : I)⁆) =
    -(∑ i, ⁅(b i : I), c ((⁅x, (d i : I)⁆ : I) : L)⁆) at hh
  have hcx (y : I) : ⁅x, c (y : L)⁆ = c ((⁅x, y⁆ : I) : L) + ⁅y, c x⁆ := by
    rw [LieIdeal.coe_bracket_of_module, LieSubmodule.coe_bracket, hc x (y : L), sub_add_cancel]
  simp only [m₀, hC_apply, lie_sum, hJac x (b _) _, hcx, lie_add, Finset.sum_add_distrib]
  rw [hh, ← add_assoc, neg_add_cancel, zero_add]

/-- The first Whitehead lemma, obtained by induction from the irreducible case. -/
private theorem cocycle_inner (N : Type*)
    [AddCommGroup N] [Module F N] [LieRingModule L N] [LieModule F L N] [FiniteDimensional F N]
    (c : L →ₗ[F] N) (hc : IsCocycle c) :
    ∃ m : N, ∀ x : L, c x = ⁅x, m⁆ := by
  classical
  by_cases hM : Nontrivial N
  · by_cases hs : ∃ W : LieSubmodule F L N, W ≠ ⊥ ∧ W ≠ ⊤
    · obtain ⟨W, hW₀, hW₁⟩ := hs
      let q := LieSubmodule.Quotient.mk' W
      have hq : IsCocycle (q.toLinearMap.comp c) := by
        intro x y
        change q (c ⁅x, y⁆) = q (⁅x, c y⁆) - q (⁅y, c x⁆)
        rw [hc, map_sub]
      obtain ⟨mQ, hmQ⟩ := cocycle_inner (N ⧸ W) (q.toLinearMap.comp c) hq
      obtain ⟨m, hm⟩ := LieSubmodule.Quotient.surjective_mk' W mQ
      let g : L →ₗ[F] N := c - (LieModule.toEnd F L N).toLinearMap.flip m
      have hg (x : L) : g x = c x - ⁅x, m⁆ := rfl
      have hgW (x : L) : g x ∈ W := by
        apply (LieSubmodule.Quotient.mk_eq_zero W).mp
        change q (g x) = 0
        have hx : q (c x) = ⁅x, mQ⁆ := hmQ x
        rw [hg, map_sub, LieModuleHom.map_lie, hm, hx, sub_self]
      let gW : L →ₗ[F] W := g.codRestrict W.toSubmodule hgW
      have hW : IsCocycle gW := by
        intro x y
        apply Subtype.ext
        change g ⁅x, y⁆ = ⁅x, g y⁆ - ⁅y, g x⁆
        simp only [hg, hc x y, lie_lie x y m, lie_sub]
        abel
      obtain ⟨w, hw⟩ := cocycle_inner W gW hW
      refine ⟨m + (w : N), fun x => ?_⟩
      have hx : g x = ⁅x, (w : N)⁆ := congrArg (fun z : W => (z : N)) (hw x)
      rw [hg, sub_eq_iff_eq_add, add_comm] at hx
      rwa [lie_add]
    · have : LieModule.IsIrreducible F L N :=
        LieModule.IsIrreducible.mk fun W hW => by
          by_contra h
          exact hs ⟨W, hW, h⟩
      exact cocycle_inner_irreducible c hc
  · have : Subsingleton N := not_nontrivial_iff_subsingleton.mp hM
    exact ⟨0, fun _ => Subsingleton.elim _ _⟩
termination_by Module.finrank F N
decreasing_by
  · have hpos := (Module.finrank_pos_iff (R := F)).mpr ((LieSubmodule.nontrivial_iff_ne_bot F L N).mpr hW₀)
    have hd := Submodule.finrank_quotient_add_finrank W.toSubmodule
    change Module.finrank F (N ⧸ W) + Module.finrank F W = Module.finrank F N at hd
    change Module.finrank F (N ⧸ W) < Module.finrank F N
    omega
  · change Module.finrank F W.toSubmodule < Module.finrank F N
    rw [← finrank_top (R := F) (M := N)]
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne le_top fun h => hW₁ ?_
    exact LieSubmodule.toSubmodule_injective (h.trans LieSubmodule.top_toSubmodule.symm)

private theorem ordinary_completelyReducible : CompletelyReducible F L M := by
  intro U hU
  let W : LieSubmodule F L M := { __ := U, lie_mem := fun {x m} h => hU x m h }
  obtain ⟨J, hJ⟩ := Submodule.exists_isCompl U
  let p : M →ₗ[F] W := U.projectionOnto J hJ
  have hp (w : W) : p (w : M) = w := Submodule.projectionOnto_apply_left hJ w
  let K : LieSubmodule F L (M →ₗ[F] W) :=
    { carrier := { f | ∀ w : W, f (w : M) = 0 }
      zero_mem' := by simp
      add_mem' := fun hf hg w => by simp [hf w, hg w]
      smul_mem' := fun r f hf w => by simp [hf w]
      lie_mem := by
        intro x f hf w
        change ∀ w : W, f (w : M) = 0 at hf
        rw [LieHom.lie_apply, hf w, lie_zero, ← LieSubmodule.coe_bracket, hf, sub_zero] }
  let c : L →ₗ[F] K :=
    ((LieModule.toEnd F L (M →ₗ[F] W)).toLinearMap.flip p).codRestrict K.toSubmodule
      (fun x w => by
        change ⁅x, p⁆ (w : M) = 0
        rw [LieHom.lie_apply, hp w, ← LieSubmodule.coe_bracket, hp, sub_self])
  have hc : IsCocycle c := by
    intro x y
    apply Subtype.ext
    exact lie_lie x y p
  obtain ⟨f, hf⟩ := cocycle_inner K c hc
  let r : M →ₗ[F] W := p - (f : M →ₗ[F] W)
  have hr (x : L) : ⁅x, r⁆ = 0 := by
    have h := congrArg (fun z : K => (z : M →ₗ[F] W)) (hf x)
    change ⁅x, p⁆ = ⁅x, (f : M →ₗ[F] W)⁆ at h
    simp only [r, lie_sub, h, sub_self]
  refine ⟨LinearMap.ker r, ?_, LinearMap.isCompl_of_proj (p := U) (f := r) ?_⟩
  · intro x m hm
    change r ⁅x, m⁆ = 0
    have hz : r m = 0 := hm
    have h := LinearMap.congr_fun (hr x) m
    rw [LieHom.lie_apply, LinearMap.zero_apply, sub_eq_zero] at h
    rw [← h, hz, lie_zero]
  · intro w
    change p (w : M) - (f : M →ₗ[F] W) w = w
    have hz : (f : M →ₗ[F] W) (w : M) = 0 := f.2 w
    rw [hp, hz, sub_zero]

end

end QAlgorithms.Papers.Independent.Next46.P22

open QAlgorithms.Papers.Independent.Next46.P22

variable {F H L : Type*} [Field F] [Ring H] [HopfAlgebra F H] [LieRing L] [LieAlgebra F L]
variable {V : Type*} [AddCommGroup V] [Module F V]
variable [LieRingModule L V] [LieModule F L V]

theorem solution [CharZero F] [FiniteDimensional F L] [FiniteDimensional F V]
    (hL : Semisimple F L) (rhoL : RightComodule F H L) (hr : ComoduleLie rhoL)
    (rhoV : RightComodule F H V) (hV : CoCompatible rhoL rhoV)
    (t : H →ₗ[F] F) (ht : NormalizedAdIntegral t) :
    IrreducibleDecomposition (L := L) (CoStable rhoV) := by
  have : LieAlgebra.HasTrivialRadical F L := ⟨hL⟩
  exact theorem8 rhoL hr rhoV hV t ht ordinary_completelyReducible
