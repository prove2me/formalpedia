-- Prove2me | solution 1 for GroundTheory.PAdicHodge.isGalois_untiltField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T11:11:58.548801+00:00
-- url     : https://prove2.me/submissions/8162f44c-f8f6-4b24-8e5b-40e3c16477bb

import Mathlib
import Definitions.hex_45.hex_95.Def_GroundTheory_PAdicHodge_UntiltGalois
import Definitions.hex_5e.hex_f5.Def_GroundTheory_PAdicHodge_UntiltGaloisCorr
import Theorems.hex_d0.hex_3a.Thm_GroundTheory_PAdicHodge_untiltAutHom_bijective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
variable {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [NontriviallyNormedField C] [IsUltrametricDist C] [NormedAlgebra K C]
variable {p : ℕ} [Fact p.Prime] [IsPerfectoidField K p] [IsPerfectoidField C p]
local notation "K♭" => Tilt K NormedField.valuation (normInteger K) normInteger_integers p
local notation "C♭" => Tilt C NormedField.valuation (normInteger C) normInteger_integers p
local notation "𝒪K♭" => PreTilt (normInteger K) p
local notation "𝒪C♭" => PreTilt (normInteger C) p
namespace GroundTheory.PAdicHodge
theorem _root_.solution (N : IntermediateField K♭ C♭) [FiniteDimensional K♭ N]
    [IsGalois K♭ N] : IsGalois K (untiltField K C p N) :=
  (untiltAutHom_bijective N).2
end GroundTheory.PAdicHodge
