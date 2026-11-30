-- Prove2me | solution 1 for Formalism.L2.Pj.CurveLoc.good_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:18:11.847184+00:00
-- url     : https://prove2.me/submissions/ac0f0ead-e15e-4bfd-9636-6c8d17633026

import Definitions.hex_7e.hex_c8.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveComp
import Definitions.hex_5a.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveCountA
import Definitions.hex_6a.hex_23.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLoc
import Theorems.hex_06.hex_4d.Thm_Formalism_L2_Pj_CurveLoc_phiZ_fraction_base
import Theorems.hex_00.hex_c7.Thm_Formalism_L2_Pj_CurveLoc_phiZ_polX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps ReciprocityTheory.ChartRestriction.G.Geo.Tor TensorProduct
open Formalism.L2.Pj.CurveLoc
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
  (N : ℕ) {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
variable {Ω : Type} [Field Ω] [Algebra B.KO Ω] (gF : X.Forms →ₐ[B.KO] Ω)
namespace Formalism.L2.Pj.CurveLoc
theorem _root_.solution (hB : BirAt X N w gF) (hC : CountQAt X la N w gF) (ω : Ω) :
    Good X la N w gF (psiZ X la N w gF ω) := by
  obtain ⟨k, g, Pw, hPw, hne, he⟩ := hB ω
  have hG : emb X la N (X.inc (wsmul k wL) g) ∈ Vw X la N (addL (wt0 D j) wL k) := by
    rw [addL, zero_weight_add]
    exact emb_mem_Vw X la N _ g
  refine ⟨fr0 X la N w k _ hG, polX X la N w Pw, fun 𝔮 h𝔮 hJ hK => hC 𝔮 h𝔮 hJ hK Pw hPw hne, ?_⟩
  rw [phiZ_polX X la N w gF hPw, phiZ_fraction_base, ← he, map_mul]
  ring
end Formalism.L2.Pj.CurveLoc
