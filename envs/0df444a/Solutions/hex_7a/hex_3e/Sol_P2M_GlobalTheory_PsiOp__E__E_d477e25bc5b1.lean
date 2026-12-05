-- Prove2me | solution 1 for P2M_GlobalTheory_PsiOp__E__E_d477e25bc5b1
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:21:51.201669+00:00
-- url     : https://prove2.me/submissions/ed66a9a1-8b25-47c6-abb9-e19c6896cf31

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_38.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleRingFreeOverFrobeniusImageStatement
import Definitions.hex_9d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachFunctorRingPsiOperatorExistsOfGood
import Theorems.hex_f5.hex_f8.Thm_GlobalTheory_PsiOp_hom_ext
import Theorems.hex_17.hex_39.Thm_P2M_GlobalTheory_PsiOp_let__let__bdbdb00ae191
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
open GlobalTheory GlobalTheory.PsiOp
open Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
theorem solution (g : W.Gam) (x : W.EE) : W.φE (W.γE g x) = W.γE g (W.φE x) := by
  have := hom_ext W ((W.φE : W.EE →+* W.EE).comp (W.γE g : W.EE →+* W.EE))
    ((W.γE g : W.EE →+* W.EE).comp (W.φE : W.EE →+* W.EE)) (fun a => by
      simp only [RingHom.comp_apply, RingHom.coe_coe]
      rw [W.γE_ext, W.φE_ext, W.φE_ext, W.γE_ext, letφ_letγ])
  exact RingHom.congr_fun this x
