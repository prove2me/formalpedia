-- Prove2me | solution 1 for Formalism.ELL.CubeThreeAlt.psubst_mem
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T18:14:38.378737+00:00
-- url     : https://prove2.me/submissions/5d70ab8a-bc1b-498f-9b0a-eac2a434f28d

import Definitions.hex_c3.hex_cd.Def_Formalism_EllipticTorsion_CoeffRing
import Definitions.hex_eb.hex_c2.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_WChord
import Definitions.hex_95.hex_41.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_ExistsUnitFactor
import Definitions.hex_9d.hex_27.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_WSubst
import Definitions.hex_c6.hex_d5.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_WSeries
import Definitions.hex_38.hex_1b.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_CubeThree
import Theorems.hex_34.hex_aa.Thm_Formalism_ELL_CubeThreeAlt_mem_TT
import Theorems.hex_43.hex_7e.Thm_Formalism_ELL_CubeThreeAlt_subst_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
universe u
noncomputable section
open Formalism Formalism.ELL
open Formalism.ELL.CubeThreeAlt
open WeierstrassChordSeries
variable {K : Type u} [Field K]
local notation "cc" => MvPowerSeries.constantCoeff
variable {W : WeierstrassCurve K} {σ : Type}
namespace Formalism.ELL.CubeThreeAlt
theorem _root_.solution {f : PowerSeries K} (hf : ∀ n, coeff n f ∈ Sadj W)
    {a : MvPowerSeries σ K} (ha : a ∈ TT W σ) (ha0 : cc a = 0) : f.subst a ∈ TT W σ := by
  have hfU : (f : MvPowerSeries Unit K) ∈ TT W Unit := by
    rw [mem_TT]
    intro e
    have he : e = Finsupp.single () (e ()) := by
      ext
      simp
    rw [he]
    exact hf (e ())
  exact subst_mem hfU (fun _ => ha) (fun _ => ha0)
end Formalism.ELL.CubeThreeAlt
