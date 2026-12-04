-- Prove2me | solution 1 for GroundTheory.Global.DirichletHecke.coe_heckeCharacter_uniformizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:37:31.263671+00:00
-- url     : https://prove2.me/submissions/dd1749ef-5da1-4b0c-8cd3-a35df5b7f5f8

import Mathlib
import Definitions.hex_b5.hex_6f.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeDefs
import Definitions.hex_28.hex_8e.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeLocal
import Theorems.hex_a8.hex_fc.Thm_GroundTheory_Global_DirichletHecke_proj_unitPart_inv_uniformizer
import Theorems.hex_c6.hex_86.Thm_GroundTheory_Global_DirichletHecke_coe_heckeCharacter_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
namespace GroundTheory.Global.DirichletHecke
theorem _root_.solution {v : HeightOneSpectrum (𝓞 ℚ)} (hv : ¬ prime v ∣ N) :
    (heckeCharacter χ (IdeleClassGroup.mk ℚ (finiteEmbedding v (uniformizer v))) : ℂ) = χ (prime v) := by
  rw [coe_heckeCharacter_apply, proj_unitPart_inv_uniformizer hv]
end GroundTheory.Global.DirichletHecke
