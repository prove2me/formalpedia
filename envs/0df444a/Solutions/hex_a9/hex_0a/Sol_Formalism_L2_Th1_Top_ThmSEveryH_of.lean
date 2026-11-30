-- Prove2me | solution 1 for Formalism.L2.Th1.Top.ThmSEveryH_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:13:47.705371+00:00
-- url     : https://prove2.me/submissions/25c0905d-983e-4cf8-a5d6-8bfe94928871

import Definitions.hex_f6.hex_3c.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementJ
import Definitions.hex_cd.hex_c2.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementE
import Definitions.hex_d7.hex_bb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementF
import Definitions.hex_45.hex_a8.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussEveryOrth7
import Definitions.hex_b4.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HasCMByStable
import Definitions.hex_72.hex_22.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_OneLetterGaussTranslateOfCmCase
import Theorems.hex_db.hex_02.Thm_Formalism_L2_Th1_Top_HAux_data
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.H (CmOK)
namespace Formalism.L2.Th1.Top
theorem _root_.solution (hX : StructureTheoremCM) (hN : LTNormExists) (hK : uniformGaussModelConditionEquivalent) : ThmSEveryH := by
  intro hL hκ a₀ b₀ c₀ dK ha hdK hOK l _ h5 hd hin ι g2 g3 ε hg hε hth
  obtain ⟨hsq, hmod, hcm⟩ := HAux.data ha hdK hOK
  obtain ⟨s2, c, hc, hs2, e2, e3, es, tail⟩ :=
    hX dK (Formalism.L2.Th1.F.cmPair a₀ b₀ dK ha hdK) hsq hmod hcm l h5 hd hin ι g2 g3 ε hg hε hth
  obtain ⟨lam, hlam, hLT⟩ := hN l _ ι g2 g3 s2 ε c hc hε e2 e3 es
  refine ⟨s2, lam, hlam, hs2, hLT, ?_⟩
  intro n _ _ h Λ g₀ hLat
  obtain ⟨κ, k1, k2, k3, hθ⟩ := hK hL hκ a₀ b₀ c₀ dK ha hdK lam hlam hOK n h Λ g₀ hLat
  refine ⟨κ, k1, k2, k3, fun θ hθm hten => ?_⟩
  obtain ⟨g₁, i1, i2, hK1⟩ := hθ θ hθm hten l h5 ι
  refine ⟨g₁, i1, i2, ?_⟩
  intro t N hN0 hlN ht σ hσ γ B' hFr F hF ν r0 r1 _
  obtain ⟨cS, c1, c2, c3⟩ := tail σ hσ F hF ν r0 r1
  refine ⟨cS, c1, c2, ?_⟩
  intro om oms ϖ μ hϖ hO hT hμ0 hμ f f' hH
  exact c3 om oms ϖ μ hϖ hO hT hμ0 hμ n f f' hH _ γ hFr.1
    (hK1 g2 g3 ε s2 hLT hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2.1 hε hth t N hN0 hlN ht σ γ B' hFr)
end Formalism.L2.Th1.Top
