-- Prove2me | solution 1 for P2M_GlobalTheory_PsCo_Pc_IsPC__isPCG_eb2eb2d1e9d3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:12:44.51855+00:00
-- url     : https://prove2.me/submissions/b2023fc4-c3b0-4137-9c2b-83bc246e18ef

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_43.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TestFnConstTermVanishX
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.Orb
open scoped ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc
open Formalism.REAL (UJ KG)
open Formalism.MainNotions.S (IsDS)
namespace GlobalTheory.PsCo.Pc
namespace IsPC'
theorem _root_.solution {r : ℕ} {ε : Fin r → Bool} {lam : Fin r → ℤ} {μ : Measure (UJ ε)} {X : Type} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] {D : Matrix (Fin r) (Fin r) ℂ → (X →L[ℂ] X)} {hD : IsDS ε (fun a => (lam a : ℝ)) D}
    {f : UJ ε → ℂ} (h : IsPC' ε lam μ D hD f) : haveI := hD.1; IsPCG (ujMat ε) μ (ujRep hD.2.2.1) f :=
  haveI := hD.1
  ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
end IsPC'
end GlobalTheory.PsCo.Pc
