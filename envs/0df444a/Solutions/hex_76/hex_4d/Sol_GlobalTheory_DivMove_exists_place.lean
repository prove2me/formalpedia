-- Prove2me | solution 1 for GlobalTheory.DivMove.exists_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:36:21.029484+00:00
-- url     : https://prove2.me/submissions/7ce8aa26-c21e-425b-af52-bbd957c83565

import Mathlib
import Definitions.hex_f3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfRegularForms
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankWeightComponentEq
import Definitions.hex_6a.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalIsometry
import Definitions.hex_18.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabIffLoc
import Definitions.hex_d1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivGOfLocalIsometry
import Definitions.hex_ea.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorSupportTransferRank
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_6b.hex_77.Thm_GlobalTheory_PlaceComp_isIdemOf_algebraMap
import Theorems.hex_93.hex_a1.Thm_GlobalTheory_SuppLocal_idem_mul_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult Formalism.IndefR.Links GlobalTheory.SphPar
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DivMove
namespace GlobalTheory.DivMove
theorem _root_.solution {D : D7} {P : HeightOneSpectrum (𝓞 D.host.E)} {e f : Formalism.L2.Theta.AE D}
    (h : IsPrimeIdem P e f) :
    ∃ v : HeightOneSpectrum (𝓞 D.host.F), GlobalTheory.PlaceComp.IsIdemOf D.host.E v f ∧ f * e = e := by
  rcases h with ⟨he, rfl⟩ | ⟨rfl, ⟨v, ε, ⟨a, rfl, h1, h2⟩, he⟩, -⟩
  · obtain ⟨hee, hec, v, ε, ⟨a, rfl, h1, h2⟩, hs⟩ := he.1
    refine ⟨v, ?_, ?_⟩
    · rw [hs]; exact GlobalTheory.PlaceComp.isIdemOf_algebraMap h1 h2
    · rw [add_mul, hee, mul_comm, hec, add_zero]
  · have hi : GlobalTheory.PlaceComp.IsIdemOf D.host.E v f := by
      rw [he]; exact GlobalTheory.PlaceComp.isIdemOf_algebraMap h1 h2
    exact ⟨v, hi, (GlobalTheory.SuppLocal.idem_mul_iff hi f).2 ⟨hi.1, hi.2.2⟩⟩
end GlobalTheory.DivMove
