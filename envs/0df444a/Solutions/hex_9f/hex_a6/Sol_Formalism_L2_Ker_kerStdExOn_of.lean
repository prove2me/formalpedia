-- Prove2me | solution 1 for Formalism.L2.Ker.kerStdExOn_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:17:35.324466+00:00
-- url     : https://prove2.me/submissions/a2039c3a-5e14-4fb6-8869-8c9c8dbec4b8

import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_cc.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_EmbCInjective
import Definitions.hex_0d.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_SelfDualComap
import Definitions.hex_e1.hex_98.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_SelfDualFourfoldCurveIdealLattice
import Definitions.hex_42.hex_99.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_LocNormAmbOfOf
import Definitions.hex_fe.hex_54.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_IntCurveOfScale
import Definitions.hex_35.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_IsTorsionPointStandardCM
import Definitions.hex_4a.hex_82.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapAll
import Definitions.hex_58.hex_41.Def_Formalism_LocalToGlobal_AlgebraicTheory_LocNormScale
import Definitions.hex_7d.hex_80.Def_Formalism_LocalToGlobal_AlgebraicTheory_SplitPlaceScaledBound
import Definitions.hex_f7.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormInter
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormPow
import Definitions.hex_44.hex_2d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms
import Theorems.hex_ce.hex_eb.Thm_Formalism_L2_Ker_kerStdLatOn_of
import Theorems.hex_3e.hex_6e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_hst
import Theorems.hex_15.hex_fe.Thm_Formalism_L2_Ker_KS_exists_cmOK
import Theorems.hex_59.hex_61.Thm_Formalism_L2_Ker_dMod8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.MainNotions Formalism.L2.Col
open Formalism.L2.Th1.H (cmL CmOK)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.AlgTh (KerStd)
namespace Formalism.L2.Ker
theorem _root_.solution (Q : D7 → ℕ → Prop) (hK : ∀ D, KappaOn Q D) : KerStdExOn Q := by
  intro D X s cc δ B χ cD hok hcc hδ hχ
  have hd : 0 < D.host.d := D.host.hyp.2.1.pos
  obtain ⟨a₀, b₀, c₀, ha, lam, hlam, hcm, hL⟩ := KS.exists_cmOK D.host.d hd (dMod8 D) D.host.hyp.2.1 B.L (Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.SO.hst B)
  have hl : (cmL a₀ b₀ D.host.d ha hd lam hlam).lattice.toAddSubgroup = TaylorLogMetric.lamOf D cc δ := by rw [hL]; exact B.lat
  refine ⟨a₀, b₀, c₀, ha, hd, lam, hlam, hcm, hl, ?_⟩
  intro a b N N' p _ ι hae hbe hN hN' hsN hsN' hdisc hcD hp hQ
  exact kerStdLatOn_of Q hK D X s cc δ B χ cD a b N N' a₀ b₀ c₀ ha hd lam hlam p ι hok hcc hδ hχ hcm hl hae hbe hN hN' hsN hsN' hdisc hcD hp hQ
end Formalism.L2.Ker
