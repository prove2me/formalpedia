-- Prove2me | solution 1 for GlobalTheory.DownLift.SplitCoef.toEAf_idem_mul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:32:59.304828+00:00
-- url     : https://prove2.me/submissions/36d7e93c-b714-4571-8ded-8b5d779ec673

import Definitions.hex_41.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasShape
import Definitions.hex_11.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorsKilledHeisenbergAverageIsotropic
import Definitions.hex_55.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonvanishingFiniteDatumDefiniteLift
import Definitions.hex_f3.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulOfResSNeOne
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_20.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIdempotentPlaceChartFiniteAdeles
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_d3.hex_19.Thm_GlobalTheory_SplitScalar_adele_ext
import Theorems.hex_4a.hex_ba.Thm_GlobalTheory_SplitScalar_infPart_splitIdem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.DownLift.SplitCoef
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.SplitCoef
variable {D : D7}
namespace GlobalTheory.DownLift.SplitCoef
theorem _root_.solution {e : AE D} (he : IsSplitIdem D e) (a : AE D) :
    toEAf D (e * a) = 0 ↔ e * a = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  apply GlobalTheory.SplitScalar.adele_ext
  · rw [map_mul, GlobalTheory.SplitScalar.infPart_splitIdem he, zero_mul, map_zero]
  · rw [map_zero]
    change (Algebra.TensorProduct.comm D.host.F (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F) D.host.E) (finPart D (e * a)) = 0 at h
    exact (map_eq_zero_iff _ (Algebra.TensorProduct.comm D.host.F (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F) D.host.E).injective).1 h
end GlobalTheory.DownLift.SplitCoef
