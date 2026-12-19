-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZShell.SwapPair.exists_pairing_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T09:45:33.247776+00:00
-- url     : https://prove2.me/submissions/556c85d4-06ba-4720-825c-406706ee8eb6

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_44.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedCommuteOfIrreducible
import Definitions.hex_a7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestDerivativeOfProduct
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_e8.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingSegmentProduct
import Theorems.hex_5b.hex_96.Thm_GlobalTheory_CompanionTheory_BZShell_SwapPair_exists_form_of_equiv_contra
import Theorems.hex_17.hex_d8.Thm_GlobalTheory_CompanionTheory_BZShell_SwapPair_product_two_contragredient_equiv
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_4e.hex_92.Thm_GlobalTheory_CompanionTheory_LeibOrd_Chain_tw
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_27.hex_05.Thm_GlobalTheory_Phase_GaussSum_twist
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist
import Theorems.hex_d4.hex_88.Thm_GlobalTheory_SmGL_isSmooth_parInd
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil GlobalTheory.JHMult GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.CompanionTheory.BZSegComm GlobalTheory.CompanionTheory.BZShell
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZShell GlobalTheory.CompanionTheory.BZShell.SwapPair
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.CompanionTheory.BZShell.SwapPair
theorem _root_.solution (m : ℕ) (σ : IrrRep (GL (Fin (m + 1)) k))
    (hirr : (multiProd (GlobalTheory.Published.consecBlocks 2 (m + 1)) (segTerm σ.ρ 2)).IsIrreducible) {N : ℕ}
    (h : (m + 1) + (m + 1) = N) :
    ∃ B : ((((gOf σ).tw 1).prod (gOf σ)).cast h).V →ₗ[ℂ]
        (((gDual σ).prod ((gDual σ).tw (-1))).cast h).V →ₗ[ℂ] ℂ,
      (∀ g v v', B ((((gOf σ).tw 1).prod (gOf σ)).cast h |>.ρ g v)
        (((gDual σ).prod ((gDual σ).tw (-1))).cast h |>.ρ g v') = B v v') ∧
      ∀ v, v ≠ 0 → ∃ v', B v v' ≠ 0 := by
  subst h
  exact (product_two_contragredient_equiv σ hirr).elim fun E =>
    exists_form_of_equiv_contra (prod2 (k := k) rfl (twist σ.ρ (dpow (m + 1) 1)) σ.ρ) (isSmooth_parInd _ _) _ E
end GlobalTheory.CompanionTheory.BZShell.SwapPair
