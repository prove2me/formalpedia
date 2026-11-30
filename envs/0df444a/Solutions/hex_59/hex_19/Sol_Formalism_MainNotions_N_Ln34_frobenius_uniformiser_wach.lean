-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.frobenius_uniformiser_wach
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:22:34.082949+00:00
-- url     : https://prove2.me/submissions/992bb4ac-4a2b-4178-9fd9-c4677543920d

import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf
import Theorems.hex_ab.hex_69.Thm_Formalism_MainNotions_N_Ln34_frobpin_local
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀]
    [Field K] [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
    (I : Ideal (LetA O n)) (hI : IsAdicComplete I ↥(W.N T))
    (hQI : W.Q ∈ I) (hφI : ∀ a ∈ I, W.φA a ∈ I) (hs1 : W.s = 1)
    (hNl : W.N T = ⨆ i, W.Nl T i) (h' : ℕ)
    (hp5 : ∀ i, ∀ x ∈ W.Nl T (i - 1), W.Q ^ h' • W.φD T x ∈ W.N T)
    (e s' M : ℕ) (π' : LetA O n) (E : ZMod n → Polynomial O)
    (hp9 : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations W e s' π' E) (hsM : h' + 1 ≤ s' * M) : FrobPiN W T π' M := by
  obtain ⟨hπΔ, -, ⟨w, hw⟩, -, ⟨w₁, hw₁⟩, ⟨u, hu⟩, -, -⟩ := hp9
  have hQq : W.Q = W.q := by
    rw [LocWach.Q, hs1, Nat.sub_self, pow_zero]
    rfl
  have hE : Formalism.MainNotions.DeltaInvariantLattices.Eat E π' = ((w₁⁻¹ : (LetA O n)ˣ) : LetA O n) * W.Q := by
    rw [hQq, hw₁, ← mul_assoc, Units.inv_mul, one_mul]
  have hEI : Formalism.MainNotions.DeltaInvariantLattices.Eat E π' ∈ I := by
    rw [hE]
    exact Ideal.mul_mem_left _ _ hQI
  have hQN : ∀ y ∈ W.N T, W.Q ^ h' • W.φD T y ∈ W.N T := by
    intro y hy
    rw [hNl] at hy
    refine Submodule.iSup_induction (fun i => W.Nl T i)
      (motive := fun y => W.Q ^ h' • W.φD T y ∈ W.N T) hy ?_ ?_ ?_
    · intro i x hx
      exact hp5 (i + 1) x (by rwa [add_sub_cancel_right])
    · rw [map_zero, smul_zero]
      exact Submodule.zero_mem _
    · intro x y hx hy
      rw [map_add, smul_add]
      exact Submodule.add_mem _ hx hy
  have hN : ∀ y ∈ W.N T, Formalism.MainNotions.DeltaInvariantLattices.Eat E π' ^ h' • W.φD T y ∈ W.N T := by
    intro y hy
    rw [hE, mul_pow, mul_smul]
    exact (W.N T).smul_mem _ (hQN y hy)
  have hπΔ' : ∀ δ ∈ W.DelF, W.γA δ π' = π' := fun δ hδ => hπΔ δ hδ
  have hunit : IsUnit (algebraMap (LetA O n) W.EE π') := by
    rw [hw, map_mul, map_pow]
    exact (w.isUnit.map _).mul (W.EE_π.pow _)
  exact frobpin_local W T I hI hφI π' (Formalism.MainNotions.DeltaInvariantLattices.Eat E π') u s' h' M hu hEI hsM hN hπΔ' hunit
end Formalism.MainNotions.N.Ln34
