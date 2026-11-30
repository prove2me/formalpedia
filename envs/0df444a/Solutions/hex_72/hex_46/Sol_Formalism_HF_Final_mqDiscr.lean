-- Prove2me | solution 1 for Formalism.HF.Final.mqDiscr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-24T12:56:27.555803+00:00
-- url     : https://prove2.me/submissions/111954bd-8a42-4580-8065-c5b0254ab247

import Definitions.hex_a5.hex_79.Def_Formalism_DirichletDensity_DirichletDensityProofs_QuadDiscr
import Definitions.hex_f4.hex_6a.Def_Formalism_DirichletDensity_DirichletDensityProofs_MQDiscr
import Definitions.hex_51.hex_0c.Def_Formalism_DirichletDensity_DirichletDensityProofs_APLogDensity
import Definitions.hex_25.hex_6e.Def_Formalism_DirichletDensity_DirichletDensityProofs_LogToDir
import Definitions.hex_e5.hex_20.Def_Formalism_DirichletDensity_DirichletDensityProofs_HostDensityArith
import Definitions.hex_72.hex_ff.Def_Formalism_DirichletDensity_DirichletDensityProofs_HostDensity
import Definitions.hex_d2.hex_e5.Def_Formalism_DirichletDensity_HostDensityArith
import Theorems.hex_f7.hex_45.Thm_Formalism_HF_Final_quadDiscr
import Theorems.hex_da.hex_38.Thm_Formalism_HF_mqDiscr_of
import Theorems.hex_00.hex_e1.Thm_Formalism_HF_quadDiscr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HF Formalism.HF.Final
namespace Formalism.HF.Final
theorem _root_.solution : Formalism.HF.MQDiscr := Formalism.HF.mqDiscr_of quadDiscr
end Formalism.HF.Final
