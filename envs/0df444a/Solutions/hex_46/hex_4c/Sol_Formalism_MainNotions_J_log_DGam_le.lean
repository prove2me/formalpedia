-- Prove2me | solution 1 for Formalism.MainNotions.J.log_DGam_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:20:53.038733+00:00
-- url     : https://prove2.me/submissions/06812db2-8c34-4180-b4ca-efd9fb8d4c13

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Theorems.hex_b7.hex_56.Thm_Formalism_MainNotions_J_fN_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Pointwise
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.HN
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.MainNotions.J
theorem _root_.solution (hN : SizeN L) (hEta : SizeEta L) (hNodes : SizeNodes L) (C : ℝ)
    (hC : FactDGam D C) (u : D.what₂.Word) :
    Real.log ((D.mem u).C.DGam : ℝ) ≤ |C| * 10 * L.sc.X'' D.R.n := by
  unfold FactDGam at hC
  obtain ⟨h1, h2⟩ := fN_le L hN hEta hNodes
  calc Real.log ((D.mem u).C.DGam : ℝ)
      ≤ C * D.R.f * D.R.N D.R.m * Real.log ((D.R.f : ℝ) * D.R.N D.R.m) := hC u
    _ = C * ((D.R.f : ℝ) * D.R.N D.R.m * Real.log ((D.R.f : ℝ) * D.R.N D.R.m)) := by ring
    _ ≤ |C| * ((D.R.f : ℝ) * D.R.N D.R.m * Real.log ((D.R.f : ℝ) * D.R.N D.R.m)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) h2
    _ ≤ |C| * (10 * L.sc.X'' D.R.n) := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
    _ = |C| * 10 * L.sc.X'' D.R.n := by ring
end Formalism.MainNotions.J
