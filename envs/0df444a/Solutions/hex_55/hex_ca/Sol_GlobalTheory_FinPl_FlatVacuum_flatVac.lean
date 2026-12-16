-- Prove2me | solution 1 for GlobalTheory.FinPl.FlatVacuum.flatVac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:59:30.400935+00:00
-- url     : https://prove2.me/submissions/88cd498b-07d5-4a9b-9d25-1cbd0f4da9c1

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_51.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumTransportSourceRationalIsometry
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_23.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapsSatisfyFlatLawsFinitePlacesStatement
import Definitions.hex_e6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacuaStatement
import Definitions.hex_79.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapPreservesVacuumProof
import Theorems.hex_a0.hex_a6.Thm_GlobalTheory_FinPl_FlatVacuum_wittExtendByZero_mem_completedHomLattice
import Theorems.hex_da.hex_b0.Thm_GlobalTheory_FinPl_FlatVacuum_isHalf_wittExtendByZero
import Theorems.hex_4f.hex_ab.Thm_GlobalTheory_FinPl_FlatVacuum_isLatVac_of_intertwine
import Theorems.hex_e3.hex_87.Thm_GlobalTheory_FinPl_FlatVacuum_vac_of_heisLaws
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_e3.hex_74.Thm_GlobalTheory_AdjointPair_theta_iff
import Theorems.hex_c5.hex_a8.Thm_GlobalTheory_Mem_WeilTransport_IsCoord_theta_iff
import Theorems.hex_16.hex_26.Thm_GlobalTheory_T_flatMapsSatisfyFlatLaws_finitePlaces
import Theorems.hex_ff.hex_50.Thm_GlobalTheory_WeilSrc_Zero_heisO_eqv
import Theorems.hex_ae.hex_8b.Thm_GlobalTheory_WeilSrc_Zero_theta_iff
import Theorems.hex_cb.hex_bb.Thm_GlobalTheory_WeilTieCompare_theta_iff
import Theorems.hex_96.hex_ae.Thm_P2M_GlobalTheory_FinWeilO_IsLatRep_Heisenberg__2f799c0405e1
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.FlatVacuum
variable {D : D7}
namespace GlobalTheory.FinPl.FlatVacuum
theorem _root_.solution : ∀ D : D7, GlobalTheory.FinPl.FlatVac D := by
  intro D ψ P
  refine ⟨fun ρ B J s LV LV₀ LW LW₀ h Φ hΦ => ?_, fun σ J B s LV LV₀ LW LW₀ h Φ hΦ => ?_,
    fun V V₀ T d L L₀ LT hL hL₀ hT h Φ hΦ => ?_⟩
  · exact vac_of_heisLaws ((GlobalTheory.T.flatMapsSatisfyFlatLaws_finitePlaces D ψ P).1 ρ B J s).Heisenberg₂
      (fun v hv => ⟨(h v hv).sdV, (h v hv).sdV₀, (h v hv).sdW, (h v hv).sdW₀, (h v hv).monoV, (h v hv).monoW⟩) hΦ
  · exact vac_of_heisLaws ((GlobalTheory.T.flatMapsSatisfyFlatLaws_finitePlaces D ψ P).2 σ J B s).Heisenberg₂
      (fun v hv => ⟨(h v hv).sdV, (h v hv).sdV₀, (h v hv).sdW, (h v hv).sdW₀, (h v hv).monoV, (h v hv).monoW⟩) hΦ
  · exact ⟨(GlobalTheory.WeilSrc.Zero.theta_iff d Φ).2 hΦ.1, isLatVac_of_intertwine (d.ext0 T)
      (fun u hu => wittExtendByZero_mem_completedHomLattice hL hL₀ hT h hu) (fun e u hu => isHalf_wittExtendByZero hu) (fun f w => f (d.ext0 T w))
      (fun u _ => GlobalTheory.WeilSrc.Zero.heisO_eqv d u Φ) hΦ.2⟩
end GlobalTheory.FinPl.FlatVacuum
