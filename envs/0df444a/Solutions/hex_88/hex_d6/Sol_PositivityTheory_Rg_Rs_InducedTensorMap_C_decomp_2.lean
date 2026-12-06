-- Prove2me | solution 2 for PositivityTheory.Rg.Rs.InducedTensorMap.C.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T18:45:47.641286+00:00
-- url     : https://prove2.me/submissions/c533b4d0-45d4-4a90-b539-9eff4b90d027

import Definitions.hex_06.hex_aa.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMapB
import Definitions.hex_7a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IwasawaDecompositionSmoothNearOne
import Definitions.hex_76.hex_4f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMapC
import Theorems.hex_4e.hex_cc.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_C_lowLeft
import Theorems.hex_21.hex_0a.Thm_GlobalTheory_CompanionTheory_CTFin_IwaFin_exists_unip_mul_lev


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
open PositivityTheory.Rg.Rs.InducedTensorMap.C
variable {E : Type} [Field E] [NumberField E] {r s : ℕ}
namespace PositivityTheory.Rg.Rs.InducedTensorMap.C
theorem _root_.solution (p : parab (Cinf E) (eC r s)) :
    ∃ (u : BlockIx (r + s) r → Cinf E) (m : GL (Fin r) (Cinf E) × GL (Fin s) (Cinf E)),
      p.1 = unip u * lev (Cinf E) r s m :=
  IwaFin.exists_unip_mul_lev r s p.1 (lowLeft p.2) (lowLeft (inv_mem p.2))
end PositivityTheory.Rg.Rs.InducedTensorMap.C
