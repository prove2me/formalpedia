-- Prove2me | solution 1 for GlobalTheory.Cartier.Presents.generatesAt_aeval_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:01:18.833341+00:00
-- url     : https://prove2.me/submissions/8bbe5ab3-e2bc-4502-98ca-f6dd2ca34db4

import Mathlib
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyHomologyEquiv
import Definitions.hex_a2.hex_df.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContractsOfConstant
import Theorems.hex_6d.hex_60.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_generatesAt_aeval_iff
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_1b.hex_f6.Thm_GlobalTheory_Cartier_unitAt_fnOf_iff
import Theorems.hex_59.hex_60.Thm_GlobalTheory_Twist_basicOpen_zfun
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.Adelic
open GlobalTheory GlobalTheory.Cartier
open GlobalTheory.Cartier.Presents
open CartierDiv
variable {k : Type} [Field k] {S : LinSys k} [IsIntegral S.Y] [Algebra k S.Y.functionField]
  [IsScalarTower k Γ(S.Y, ⊤) S.Y.functionField] {D : CartierDiv S.Y}
  {r : S.L.ι → S.Y.functionFieldˣ} (h : Presents D S.L r)
namespace GlobalTheory.Cartier.Presents
theorem _root_.solution {d : ℕ} {g : MvPolynomial (Fin S.N) k} (hg : g.IsHomogeneous d)
    (x : S.Y) : (d • D).GeneratesAt x (aeval (fun j => h.rat (S.b j)) g) ↔
      x ∈ nonzeroLocus (S.form hg) := by
  obtain ⟨i, hi⟩ := exists_chart S.isLB x
  have e : aeval (fun j => h.rat (S.b j) * r i) g =
      fnOf _ (gen_mem hi) (Twist.zfun (S.form hg) i) := by
    rw [LinSys.form, Twist.zfun_formSec, Twist.chartEval, map_eval₂Hom, aeval_def, coe_eval₂Hom]
    congr 1
    · exact RingHom.ext fun a => (IsScalarTower.algebraMap_apply k Γ(S.Y, ⊤) _ a).trans
        (fnOf_resG le_top _ _).symm
    · exact funext fun j => (h.rat_mul _ i (gen_mem hi)).trans
        (fnOf_resG le_rfl (gen_mem hi) _).symm
  rw [(h.isEqn i x hi).generatesAt_aeval_iff _ hg, e, unitAt_fnOf_iff hi, Twist.basicOpen_zfun]
  exact and_iff_right hi
end GlobalTheory.Cartier.Presents
