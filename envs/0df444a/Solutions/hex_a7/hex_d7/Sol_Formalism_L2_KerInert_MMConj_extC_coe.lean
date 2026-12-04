-- Prove2me | solution 1 for Formalism.L2.KerInert.MMConj.extC_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:16:25.094772+00:00
-- url     : https://prove2.me/submissions/abf4b682-87bf-4feb-ab40-7d01a1850a75

import Definitions.hex_8c.hex_17.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMIsom
import Definitions.hex_ff.hex_b8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
open Formalism.L2.KerInert.MMConj
namespace Formalism.L2.KerInert.MMConj
theorem _root_.solution {p : ℕ} [Fact p.Prime] (τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x : PadicAlgCl p) :
    extC τ (x : ℂ_[p]) = ((τ x : PadicAlgCl p) : ℂ_[p]) :=
  UniformSpace.Completion.mapRingHom_coe _ _
end Formalism.L2.KerInert.MMConj
