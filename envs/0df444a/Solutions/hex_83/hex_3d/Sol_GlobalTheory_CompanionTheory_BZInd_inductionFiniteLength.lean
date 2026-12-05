-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZInd.inductionFiniteLength
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:35:06.66707+00:00
-- url     : https://prove2.me/submissions/f8b829d4-7915-4928-9217-9228a53f9c50

import Mathlib
import Definitions.hex_c6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InductionFiniteLength
import Definitions.hex_1c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlocksParabolicInductionFiniteLength
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_29.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ParabolicInductionFiniteLength
import Definitions.hex_96.hex_fa.Def_GroundTheory_AutomorphicForms_FiniteLength
import Definitions.hex_82.hex_53.Def_GroundTheory_AutomorphicForms_FiniteLengthCuspidal
import Definitions.hex_dc.hex_d3.Def_GroundTheory_AutomorphicForms_FiniteLengthJacquet
import Definitions.hex_7e.hex_3a.Def_GroundTheory_AutomorphicForms_FiniteLengthLevi
import Definitions.hex_8f.hex_72.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviBlock
import Definitions.hex_74.hex_6b.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviJacquet
import Definitions.hex_83.hex_13.Def_GroundTheory_AutomorphicForms_FiniteLengthPieces
import Definitions.hex_6c.hex_ff.Def_GroundTheory_AutomorphicForms_FiniteLengthSeries
import Theorems.hex_93.hex_bb.Thm_GlobalTheory_BlockReorder_continuous_leviMap
import Theorems.hex_46.hex_f6.Thm_GlobalTheory_BlockReorder_hasFiniteLength_parInd
import Theorems.hex_c8.hex_3a.Thm_GlobalTheory_BlockReorder_leviMap_surjective
import Theorems.hex_89.hex_e2.Thm_GlobalTheory_CompanionTheory_BZInd_continuous_leviTo
import Theorems.hex_f8.hex_bb.Thm_GlobalTheory_CompanionTheory_BZInd_isSmoothChar_adj
import Theorems.hex_27.hex_45.Thm_GlobalTheory_CompanionTheory_BZInd_leviTo_surjective
import Theorems.hex_92.hex_40.Thm_GlobalTheory_CompanionTheory_BZInd_toIndMap_injective
import Theorems.hex_5a.hex_27.Thm_GlobalTheory_JacquetBlocks_hasFiniteLength_twist_iff
import Theorems.hex_4d.hex_01.Thm_GlobalTheory_Parabolic_mem_levi
import Theorems.hex_6a.hex_53.Thm_GlobalTheory_SmGL_hasFiniteLength_comp_iff
import Theorems.hex_75.hex_98.Thm_GroundTheory_Automorphic_IsSubquotient_exists_piece
import Theorems.hex_82.hex_49.Thm_GroundTheory_Automorphic_IsSubquotient_jacquetRep
import Theorems.hex_4a.hex_15.Thm_GroundTheory_Automorphic_IsSubquotient_of_surjective
import Theorems.hex_e1.hex_db.Thm_GroundTheory_Automorphic_IsSubquotient_subsingleton
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_76.hex_32.Thm_GroundTheory_Automorphic_Parabolic_blockEmb_commute
import Theorems.hex_75.hex_79.Thm_GroundTheory_Automorphic_Parabolic_blockEmb_mem_cellLeviSub
import Theorems.hex_35.hex_fc.Thm_GroundTheory_Automorphic_Parabolic_blockEmb_mem_unipotentRadical
import Theorems.hex_94.hex_c5.Thm_GroundTheory_Automorphic_Parabolic_blockEmb_mul_blockRest
import Theorems.hex_80.hex_7c.Thm_GroundTheory_Automorphic_Parabolic_blocks_eq_of_imp
import Theorems.hex_08.hex_da.Thm_GroundTheory_Automorphic_Parabolic_eq_iff_eq_of_lt_iff
import Theorems.hex_d3.hex_a8.Thm_GroundTheory_Automorphic_Parabolic_exists_compactOpen_unipotentRadical
import Theorems.hex_9d.hex_dd.Thm_GroundTheory_Automorphic_Parabolic_exists_embedding_leviParabolicInd
import Theorems.hex_97.hex_87.Thm_GroundTheory_Automorphic_Parabolic_exists_embedding_parabolicInd
import Theorems.hex_66.hex_26.Thm_GroundTheory_Automorphic_Parabolic_exists_indRep_blockEmb_center
import Theorems.hex_fa.hex_8e.Thm_GroundTheory_Automorphic_Parabolic_geometricLemma
import Theorems.hex_bc.hex_bd.Thm_GroundTheory_Automorphic_Parabolic_hasFiniteLength_parabolicInd_of_factors
import Theorems.hex_8b.hex_60.Thm_GroundTheory_Automorphic_Parabolic_isClosed_unipotentRadical
import Theorems.hex_dd.hex_b8.Thm_GroundTheory_Automorphic_Parabolic_isIrreducible_piece
import Theorems.hex_48.hex_be.Thm_GroundTheory_Automorphic_Parabolic_isSmooth_parabolicInd
import Theorems.hex_cd.hex_50.Thm_GroundTheory_Automorphic_Parabolic_leviEquivPi_blockRest_self
import Theorems.hex_21.hex_45.Thm_GroundTheory_Automorphic_Parabolic_normInducing_eq_one_of_mem_unipotentRadical
import Theorems.hex_f3.hex_17.Thm_GroundTheory_Automorphic_Parabolic_not_surjective_of_blockEmb
import Theorems.hex_60.hex_c2.Thm_GroundTheory_Automorphic_Parabolic_parabolicIndMap_injective
import Theorems.hex_91.hex_90.Thm_GroundTheory_Automorphic_Parabolic_rankFun_lt_iff
import Theorems.hex_1a.hex_25.Thm_GroundTheory_Automorphic_Parabolic_subsingleton_piece_of_isCuspidal
import Theorems.hex_73.hex_50.Thm_GroundTheory_Automorphic_Parabolic_surjective_frobeniusParabolic
import Theorems.hex_d4.hex_09.Thm_GroundTheory_Automorphic_Parabolic_unipotentRadical_congr
import Theorems.hex_df.hex_fe.Thm_GroundTheory_Automorphic_exists_ne_zero_of_isIrreducible
import Theorems.hex_1d.hex_72.Thm_GroundTheory_Automorphic_hasFiniteLength_of_coinvariants
import Theorems.hex_d8.hex_e3.Thm_GroundTheory_Automorphic_hasFiniteLength_of_filtration
import Theorems.hex_7a.hex_49.Thm_GroundTheory_Automorphic_hasFiniteLength_of_injective
import Theorems.hex_5b.hex_2c.Thm_GroundTheory_Automorphic_hasFiniteLength_of_isIrreducible
import Theorems.hex_bf.hex_e7.Thm_GroundTheory_Automorphic_hasFiniteLength_of_subsingleton
import Theorems.hex_f9.hex_00.Thm_GroundTheory_Automorphic_isSmooth_indRep

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000

noncomputable section
set_option maxSynthPendingDepth 1

set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β δ : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  (σ : Representation ℂ (levi F n β) W) {w : Equiv.Perm (Fin n)}
set_option maxHeartbeats 400000

private theorem bzLocal_intertwiningMap_blockEmb_eq_zero {a : Set.range δ} {V₀ : Type*} [AddCommGroup V₀]
    [Module ℂ V₀] {π₀ : Representation ℂ (GL (Fin (blockSize δ a)) F) V₀}
    (hsc : Subsingleton (JacquetModule F (blockSize δ a) (restrictFun δ (β ∘ w) a) π₀))
    (φ : Representation.IntertwiningMap π₀
      ((indRep (cellLeviSub F β δ w) (normInducing σ δ w)).comp (blockEmb F δ a))) :
    φ = 0 := by
  have hφ : ∀ y v, φ (π₀ y v) =
      indRep (cellLeviSub F β δ w) (normInducing σ δ w) (blockEmb F δ a y) (φ v) := fun y v =>
    Representation.IntertwiningMap.isIntertwining _ _ φ y v
  have hL : ∀ m' : levi F n δ, leviEquivPi F δ m' a = 1 → ∀ v, (φ v).1 m' = 0 := by
    intro m' hm' v
    let L : V₀ →ₗ[ℂ] innerJacquetSpace β δ w σ :=
      { toFun := fun v => (φ v).1 m'
        map_add' := fun x y => by
          show (φ (x + y)).1 m' = (φ x).1 m' + (φ y).1 m'
          rw [map_add]
          rfl
        map_smul' := fun c x => by
          show (φ (c • x)).1 m' = c • (φ x).1 m'
          rw [map_smul]
          rfl }
    have hLapp : ∀ v, L v = (φ v).1 m' := fun _ => rfl
    have hker : Representation.Coinvariants.ker
        (π₀.comp (unipotentRadical F (blockSize δ a) (restrictFun δ (β ∘ w) a)).subtype) ≤
          LinearMap.ker L := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨y, x⟩, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero, hLapp, hLapp]
      have hy : (y : GL (Fin (blockSize δ a)) F) ∈
          unipotentRadical F (blockSize δ a) (restrictFun δ (β ∘ w) a) := y.2
      have hc : m' * blockEmb F δ a y = blockEmb F δ a y * m' :=
        (blockEmb_commute a (y : GL (Fin (blockSize δ a)) F) m' hm').symm
      have h1 : (φ (π₀ y x)).1 m' = (φ x).1 (m' * blockEmb F δ a y) :=
        congrArg (fun f => f.1 m') (hφ y x)
      have h2 : (φ x).1 (blockEmb F δ a y * m') =
          normInducing σ δ w ⟨blockEmb F δ a y, blockEmb_mem_cellLeviSub hy⟩ ((φ x).1 m') :=
        (φ x).2.1 ⟨blockEmb F δ a y, blockEmb_mem_cellLeviSub hy⟩ m'
      have h3 := normInducing_eq_one_of_mem_unipotentRadical σ
        ⟨blockEmb F δ a y, blockEmb_mem_cellLeviSub hy⟩ (blockEmb_mem_unipotentRadical (β ∘ w) hy)
      have h4 : normInducing σ δ w ⟨blockEmb F δ a y, blockEmb_mem_cellLeviSub hy⟩ ((φ x).1 m') =
          (1 : Module.End ℂ (innerJacquetSpace β δ w σ)) ((φ x).1 m') :=
        congrArg (fun T : Module.End ℂ (innerJacquetSpace β δ w σ) => T ((φ x).1 m')) h3
      exact h1.trans ((congrArg (φ x).1 hc).trans (h2.trans (h4.trans rfl)))
    have hv : v ∈ Representation.Coinvariants.ker
        (π₀.comp (unipotentRadical F (blockSize δ a) (restrictFun δ (β ∘ w) a)).subtype) :=
      (Representation.Coinvariants.mk_eq_zero _).1 (Subsingleton.elim _ _)
    exact (hLapp v).symm.trans (LinearMap.mem_ker.1 (hker hv))
  have hall : ∀ v x, (φ v).1 x = 0 := by
    intro v x
    have h1 : blockEmb F δ a (leviEquivPi F δ x a) * blockRest F δ a x = x :=
      blockEmb_mul_blockRest a x
    have h2 : blockEmb F δ a (leviEquivPi F δ x a) * blockRest F δ a x =
        blockRest F δ a x * blockEmb F δ a (leviEquivPi F δ x a) :=
      blockEmb_commute a _ _ (leviEquivPi_blockRest_self a x)
    have h3 : (φ (π₀ (leviEquivPi F δ x a) v)).1 (blockRest F δ a x) =
        (φ v).1 (blockRest F δ a x * blockEmb F δ a (leviEquivPi F δ x a)) :=
      congrArg (fun f => f.1 (blockRest F δ a x)) (hφ _ v)
    exact (congrArg (φ v).1 (h1.symm.trans h2)).trans
      (h3.symm.trans (hL _ (leviEquivPi_blockRest_self a x) _))
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_)
  rw [Representation.IntertwiningMap.zero_toLinearMap, LinearMap.zero_apply]
  exact (Submodule.coe_eq_zero).1 (funext fun x => hall v x)

end

noncomputable section
set_option maxSynthPendingDepth 1

set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β δ : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {σ : Representation ℂ (levi F n β) W} {w : Equiv.Perm (Fin n)}

private theorem bzLocal_not_surjective_of_isCuspidal_piece [σ.IsIrreducible] (hσ : IsSmooth σ)
    (hinc : ∀ a b, β (w a) = β (w b) → δ a = δ b)
    (hprop : ∃ a b, δ a = δ b ∧ β (w a) ≠ β (w b))
    {U : Type*} [AddCommGroup U] [Module ℂ U] {τ : Representation ℂ (levi F n δ) U}
    [τ.IsIrreducible] (hτ : IsSmooth τ) (hτc : IsCuspidal τ)
    (C : Subrepresentation (indRep (cellLeviSub F β δ w) (normInducing σ δ w)))
    (p : Representation.IntertwiningMap C.toRepresentation τ) : ¬ Function.Surjective p := by
  obtain ⟨i₀, j₀, hδij, hβij⟩ := hprop

  obtain ⟨a, hi₀⟩ : ∃ a : Set.range δ, blockOf δ i₀ = a := ⟨_, rfl⟩
  have hj₀ : blockOf δ j₀ = a := (Subtype.ext hδij.symm).trans hi₀
  have hε : ∃ k l, restrictFun δ (β ∘ w) a k ≠ restrictFun δ (β ∘ w) a l := by
    refine ⟨(fiberFin δ a).symm ⟨i₀, hi₀⟩, (fiberFin δ a).symm ⟨j₀, hj₀⟩, ?_⟩
    simp only [restrictFun, Equiv.apply_symm_apply, Function.comp_apply]
    exact hβij
  exact not_surjective_of_blockEmb (isSmooth_indRep _ _) hε
    (fun z hz => exists_indRep_blockEmb_center hσ hinc hz)
    (fun V₀ _ _ π₀ hsc φ => bzLocal_intertwiningMap_blockEmb_eq_zero σ hsc φ) hτ hτc C p

end

noncomputable section
set_option maxSynthPendingDepth 1

open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Function Iwasawa
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {σ : Representation ℂ (levi F n β) W}

private theorem bzLocal_exists_piece_of_isSubquotient_jacquetRep [σ.IsIrreducible] (hσ : IsSmooth σ)
    (hc : IsCuspidal σ) {δ : Fin n → ℕ} {U : Type*} [AddCommGroup U] [Module ℂ U]
    {τ : Representation ℂ (levi F n δ) U} [τ.IsIrreducible] (hτ : IsSmooth τ)
    (hτc : IsCuspidal τ) (h : IsSubquotient τ (jacquetRep F n δ (parabolicInd F n β σ))) :
    ∃ w : Equiv.Perm (Fin n), ∃ _ : ∀ a b, δ a = δ b ↔ β (w a) = β (w b),
      IsSubquotient τ (indRep (cellLeviSub F β δ w) (normInducing σ δ w)) := by
  obtain ⟨k, w, -, V, h0, hk, -, hV, hΨ⟩ := geometricLemma (γ := δ) σ hσ
  choose Ψ _ hΨk using hΨ
  obtain ⟨j, hj⟩ := h.exists_piece V hV h0 hk
    (fun j => indRep (cellLeviSub F β δ (w j)) (normInducing σ δ (w j))) Ψ hΨk
  have hinc : ∀ a b, β (w j a) = β (w j b) → δ a = δ b := by
    by_contra hne
    have := subsingleton_piece_of_isCuspidal hc hne
    have := hj.subsingleton
    obtain ⟨u, hu⟩ := exists_ne_zero_of_isIrreducible (ρ := τ)
    exact hu (Subsingleton.elim _ _)
  refine ⟨w j, fun a b => ⟨fun hab => ?_, hinc a b⟩, hj⟩
  by_contra hne
  obtain ⟨C, p, hp⟩ := hj
  exact bzLocal_not_surjective_of_isCuspidal_piece hσ hinc ⟨a, b, hab, hne⟩ hτ hτc C p hp

end

noncomputable section
set_option maxSynthPendingDepth 1

open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Function Iwasawa
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {σ : Representation ℂ (levi F n β) W}

private theorem bzLocal_hasFiniteLength_parabolicInd_of_isCuspidal [σ.IsIrreducible] (hσ : IsSmooth σ)
    (hc : IsCuspidal σ) : HasFiniteLength (parabolicInd F n β σ) := by
  classical

  let ι := {δ : Fin n → Fin n // ∃ w : Equiv.Perm (Fin n), ∀ a b, δ a = δ b ↔ β (w a) = β (w b)}
  let dN : ι → Fin n → ℕ := fun δ i => (δ.1 i : ℕ)
  have hdN : ∀ (δ : ι) a b, dN δ a = dN δ b ↔ δ.1 a = δ.1 b := fun δ a b => Fin.val_inj
  have : ∀ δ : ι, LocallyCompactSpace (unipotentRadical F n (dN δ)) := fun δ =>
    isClosed_unipotentRadical.isClosedEmbedding_subtypeVal.locallyCompactSpace
  refine hasFiniteLength_of_coinvariants (isSmooth_parabolicInd σ)
    (fun δ : ι => unipotentRadical F n (dN δ)) (fun δ => exists_compactOpen_unipotentRadical)
    (M := fun δ => levi F n (dN δ)) (fun δ => jacquetRep F n (dN δ) (parabolicInd F n β σ))
    (fun δ m => ⟨m, _, fun v => rfl⟩) (fun δ => ?_) ?_
  ·
    obtain ⟨w', hw'⟩ := δ.2
    obtain ⟨k, w, -, V, h0, hk, -, hV, hΨ⟩ := geometricLemma (γ := dN δ) σ hσ
    choose Ψ _ hΨk using hΨ
    refine hasFiniteLength_of_filtration V hV h0 hk
      (fun j => indRep (cellLeviSub F β (dN δ) (w j)) (normInducing σ (dN δ) (w j))) Ψ hΨk
      fun j => ?_
    by_cases hinc : ∀ a b, β (w j a) = β (w j b) → dN δ a = dN δ b
    · have hiff := blocks_eq_of_imp (w' := w') hinc fun a b => (hdN δ a b).trans (hw' a b)
      have := isIrreducible_piece hσ (w j) hiff
      exact hasFiniteLength_of_isIrreducible
    · have := subsingleton_piece_of_isCuspidal hc hinc
      exact hasFiniteLength_of_subsingleton
  ·
    intro V' _ _ π _ hπ hsub
    obtain ⟨v, hv⟩ := exists_ne_zero_of_isIrreducible (ρ := π)
    have : Nontrivial V' := ⟨⟨v, 0, hv⟩⟩
    obtain ⟨β', U, _, _, τ, hτi, hτs, hτc, -, Φ, hΦ⟩ := exists_embedding_parabolicInd hπ
    have hq := surjective_frobeniusParabolic hπ Φ hΦ
    have hsubτ : IsSubquotient τ (jacquetRep F n β' (parabolicInd F n β σ)) :=
      (IsSubquotient.of_surjective _ hq).trans (hsub.jacquetRep (isSmooth_parabolicInd σ) β')
    obtain ⟨w, hw, -⟩ := bzLocal_exists_piece_of_isSubquotient_jacquetRep hσ hc hτs hτc hsubτ
    have hrank : ∀ a b, β' a = β' b ↔ (rankFun β' a : ℕ) = rankFun β' b := fun a b =>
      eq_iff_eq_of_lt_iff (fun i j => (rankFun_lt_iff β' i j).symm) a b
    let δ : ι := ⟨rankFun β', w, fun a b => Fin.val_inj.symm.trans ((hrank a b).symm.trans (hw a b))⟩
    refine ⟨δ, ?_⟩
    have hN : unipotentRadical F n (dN δ) = unipotentRadical F n β' :=
      unipotentRadical_congr (rankFun_lt_iff β')
    rw [hN]
    obtain ⟨u, hu⟩ := exists_ne_zero_of_isIrreducible (ρ := τ)
    obtain ⟨y, hy⟩ := hq u
    exact ⟨y, 0, fun h => hu (by rw [← hy, h, map_zero])⟩

end

noncomputable section
set_option maxSynthPendingDepth 1

open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Function Iwasawa
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}

private theorem bzLocal_hasFiniteLength_parabolicInd_of_isIrreducible {β : Fin n → ℕ} {W : Type*}
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (levi F n β) W} [ρ.IsIrreducible]
    (hρ : IsSmooth ρ) : HasFiniteLength (parabolicInd F n β ρ) := by
  obtain ⟨γ, h, X, _, _, τ, hτi, hτs, hτc, Φ, hΦ⟩ := exists_embedding_leviParabolicInd hρ
  have he : Injective (inductionStages τ h).toIntertwiningMap := fun a b hab =>
    (inductionStages τ h).toLinearEquiv.injective hab
  exact hasFiniteLength_of_injective
    ((inductionStages τ h).toIntertwiningMap.comp (parabolicIndMap Φ))
    (he.comp (parabolicIndMap_injective Φ hΦ))
    (bzLocal_hasFiniteLength_parabolicInd_of_isCuspidal hτs hτc)

end

noncomputable section
set_option maxSynthPendingDepth 1

open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Function Iwasawa
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}

private theorem bzLocal_hasFiniteLength_parabolicInd {β : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    {σ : Representation ℂ (levi F n β) W} (hσ : IsSmooth σ) (hfl : HasFiniteLength σ) :
    HasFiniteLength (parabolicInd F n β σ) :=
  hasFiniteLength_parabolicInd_of_factors hσ hfl fun _ _ _ _ _ hρ _ =>
    bzLocal_hasFiniteLength_parabolicInd_of_isIrreducible hρ

end

noncomputable section
set_option maxSynthPendingDepth 3

open GlobalTheory.PRep GlobalTheory.SmGL Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZInd
open GroundTheory.Automorphic.Parabolic (levi levi_le_blockUpper mem_levi sqrtModular invSqrtModular leviIncl
  parabolicInd parabolicIndSpace)
open GroundTheory.Automorphic.Iwasawa (blockUpper)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {r : ℕ} {d : Fin r → ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]

private theorem bzLocal_hasFiniteLength_parInd_std (ρ : Representation ℂ (Levi k fun a => Fin (d a)) W)
    (hρ : IsSmooth ρ) (hl : HasFiniteLength ρ) : HasFiniteLength (parInd (stdE d) ρ) := by
  have hsm : GroundTheory.Automorphic.IsSmooth (carry ρ) := by
    intro v
    have hU : IsOpen ((leviTo k d) ⁻¹' {g | ρ g v = v} ∩
        ((adj k d).ker : Set (levi k (∑ a, d a) (pos d)))) :=
      ((hρ v).preimage continuous_leviTo).inter isSmoothChar_adj
    have h1 : (1 : levi k (∑ a, d a) (pos d)) ∈ (leviTo k d) ⁻¹' {g | ρ g v = v} ∩
        ((adj k d).ker : Set (levi k (∑ a, d a) (pos d))) := by
      refine ⟨?_, (adj k d).ker.one_mem⟩
      show ρ (leviTo k d 1) v = v
      simp
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset (hU.mem_nhds h1) ?_)
    rintro x ⟨hx1, hx2⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker] at hx2
    show ((adj k d x : ℂˣ) : ℂ) • ρ (leviTo k d x) v = v
    rw [hx2, Units.val_one, one_smul]
    exact hx1
  have hfl : GlobalTheory.SmGL.HasFiniteLength (carry ρ) :=
    (GlobalTheory.JacquetBlocks.hasFiniteLength_twist_iff _ _).2
      ((GlobalTheory.SmGL.hasFiniteLength_comp_iff ρ (leviTo k d) leviTo_surjective).2 hl)
  have hind : GroundTheory.Automorphic.HasFiniteLength (parabolicInd k (∑ a, d a) (pos d) (carry ρ)) :=
    bzLocal_hasFiniteLength_parabolicInd hsm hfl
  exact GroundTheory.Automorphic.hasFiniteLength_of_injective (toIndMap ρ) (toIndMap_injective ρ) hind

end

noncomputable section
set_option maxSynthPendingDepth 3

open GlobalTheory.PRep GlobalTheory.SmGL Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZInd
open GroundTheory.Automorphic.Parabolic (levi levi_le_blockUpper mem_levi sqrtModular invSqrtModular leviIncl
  parabolicInd parabolicIndSpace)
open GroundTheory.Automorphic.Iwasawa (blockUpper)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {r : ℕ} {d : Fin r → ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
open GlobalTheory.BlockReorder

theorem solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k], GlobalTheory.SmGL.InductionFiniteLength k := by
  intro k _ _ _ _ α n m _ _ _ _ _ _ e W _ _ ρ hρ hl
  apply GlobalTheory.BlockReorder.hasFiniteLength_parInd e ρ
  refine bzLocal_hasFiniteLength_parInd_std (d := GlobalTheory.BlockReorder.blockSize m)
    (ρ.comp (GlobalTheory.BlockReorder.leviMap k e)) ?_ ?_
  · intro v
    exact (hρ v).preimage (GlobalTheory.BlockReorder.continuous_leviMap e)
  · exact (GlobalTheory.SmGL.hasFiniteLength_comp_iff ρ _ (GlobalTheory.BlockReorder.leviMap_surjective e)).2 hl

end
