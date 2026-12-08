-- Prove2me | solution 1 for GlobalTheory.IwaPlace.FreeAt.idem_mul_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T03:59:19.699251+00:00
-- url     : https://prove2.me/submissions/c3d39885-a0d0-40d8-b157-f763ea581eee

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_e6.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsPrincipalIdealRingSemiLoc
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_c0.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegralBasisOfLatticeAtPlaceStable
import Theorems.hex_d3.hex_50.Thm_GlobalTheory_IwaPlace_FreeAt_idem_mul_incA
import Theorems.hex_3d.hex_52.Thm_GlobalTheory_FinPlLoc_ePl_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace
open GlobalTheory.FinPlLoc
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.IwaPlace GlobalTheory.IwaPlace.FreeAt
variable {D : D7}
namespace GlobalTheory.IwaPlace.FreeAt
theorem _root_.solution (P : Pl D → Prop) (u : 𝓞 D.host.E) : idem D P * incA D u ∈ intAt D P := by
  refine ⟨Ideal.mul_mem_right _ _ (idem_mem_idAt P), ?_⟩
  rw [idem_mul_incA, finPart_pair]
  exact AddSubgroup.subset_closure ⟨ePl D P, ePl_int P, u, rfl⟩
end GlobalTheory.IwaPlace.FreeAt
