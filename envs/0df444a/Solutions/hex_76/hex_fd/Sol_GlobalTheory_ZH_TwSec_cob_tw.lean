-- Prove2me | solution 1 for GlobalTheory.ZH.TwSec.cob_tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:32:56.015731+00:00
-- url     : https://prove2.me/submissions/cff8721d-f810-4292-bb02-a260bfb6be97

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_fc.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PureWeightSectionToTwistedPolarisationPower
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_93.hex_88.Thm_GlobalTheory_ZH_TwSec_Cob_mul
import Theorems.hex_9e.hex_aa.Thm_GlobalTheory_ZH_TwSec_Cob_descend
import Theorems.hex_00.hex_d5.Thm_GlobalTheory_ZH_TwSec_cob_iso
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_ZH_TwSec_isProd
import Theorems.hex_e1.hex_83.Thm_GlobalTheory_ZH_TwSec_cPoint_self
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TwSec
variable {k : Type} [Field k] (Φ : FibPre k) (d : ℕ) (α : Φ.E.X)
variable {Φ d α}
variable {N : ℕ} (π : Φ.Pol N) (α)
variable (d)
namespace GlobalTheory.ZH.TwSec
theorem _root_.solution : Cob (fun p : (tw d α π).ι × Φ.N₀.ι => (tw d α π).U p.1 ⊓ Φ.N₀.U p.2)
    (fun y p q => tr (tw d α π) (𝟙 _) y p.1 q.1 * (cP Φ d α y p.2 q.2)⁻¹) := by
  have hT : (tw d α π).IsLB := LB.isLB_linComb π.PB.isLB _ _
  let W : ((tw d α π).ι × Φ.N₀.ι) × (Φ.E.O α).L.ι → Φ.E.B.left.Opens := fun p =>
    (tw d α π).U p.1.1 ⊓ Φ.N₀.U p.1.2 ⊓ (Φ.E.O α).L.U p.2
  refine Cob.descend (W' := W) Prod.fst (fun _ => inf_le_left) (fun p y hy => ?_) (fun y p hy => ?_) ?_
  · obtain ⟨a, ha⟩ := exists_chart (Φ.E.O α).isLB y
    exact ⟨(p, a), rfl, hy, ha⟩
  · rw [tr, gm_self hT (𝟙 _) y hy.1, cPoint_self Φ d α y _ hy.2, inv_one, _root_.mul_one]
  have m₀ : ∀ (j : (tw d α π).ι) y, y ∈ (tw d α π).U j → π.β.hom.left y ∈ (lbPow π.PB.L N).U (fun _ => j 0) :=
    fun j y hy => Set.mem_iInter.2 fun _ => Set.mem_iInter.1 hy 0
  have m₁ : ∀ (j : (tw d α π).ι) y, y ∈ (tw d α π).U j → y ∈ LB.wchart π.PB.L ![ψ α π 1, ψ α π 0] ![j 1, j 0] :=
    fun j y hy => Set.mem_iInter.2 (Fin.forall_fin_two.2 ⟨Set.mem_iInter.1 hy 1, Set.mem_iInter.1 hy 0⟩)
  refine ((((cob_iso π.w₀).refine (W' := W) (fun p => (fun _ _ => p.1.1 0, p.1.2))
      fun p y hy => ⟨mem_pull.2 (m₀ _ y hy.1.1), hy.1.2⟩).zpow d).mul
    (((cob_iso (π.wO α)).refine (W' := W) (fun p => (![p.1.1 1, p.1.1 0], p.2))
      fun p y hy => ⟨m₁ _ y hy.1.1, hy.2⟩).mul
      (Cob.refine (W' := W) (isProd Φ.E α) (fun p => (p.2, Φ.ch p.1.2))
        fun p y hy => ⟨hy.2, Φ.le _ hy.1.2⟩))).congr fun y p q hp hq => ?_
  have e₁ := gm_linComb π.PB.L (ψ α π) ![((N * d : ℕ) : ℤ) - 1, 1] (𝟙 _) y p.1.1 q.1.1 hp.1.1 hq.1.1
  have e₂ := gm_linComb π.PB.L ![ψ α π 1, ψ α π 0] ![1, -1] (𝟙 _) y _ _ (m₁ _ y hp.1.1) (m₁ _ y hq.1.1)
  have e₃ := (gm_pull_g (lbPow π.PB.L N) π.β.hom.left (𝟙 _) y (fun _ _ => p.1.1 0) (fun _ _ => q.1.1 0)
    (mem_pull.2 (m₀ _ y hp.1.1)) (mem_pull.2 (m₀ _ y hq.1.1))).trans
    (gm_linComb π.PB.L (fun _ : PUnit => 𝟙 _) (fun _ => (N : ℤ)) (𝟙 _ ≫ π.β.hom.left) y _ _ (m₀ _ y hp.1.1) (m₀ _ y hq.1.1))
  rw [Fin.prod_univ_two] at e₁ e₂
  rw [Fintype.prod_unique, Category.comp_id] at e₃
  refine (congrArg (· * _) e₁).trans (Eq.trans ?_ (congrArg₂ (· * ·) (congrArg (fun t => (t * _) ^ (d : ℤ)) e₃)
    (congrArg (fun t => (t * _) * _) e₂)).symm)
  change tr π.PB.L (𝟙 _ ≫ π.β.hom.left) y (p.1.1 0) (q.1.1 0) ^ (((N * d : ℕ) : ℤ) - 1) *
      tr π.PB.L (𝟙 _ ≫ ψ α π 1) y (p.1.1 1) (q.1.1 1) ^ (1 : ℤ) * _ =
    (tr π.PB.L (𝟙 _ ≫ π.β.hom.left) y (p.1.1 0) (q.1.1 0) ^ (N : ℤ) * _) ^ (d : ℤ) *
      (tr π.PB.L (𝟙 _ ≫ ψ α π 1) y (p.1.1 1) (q.1.1 1) ^ (1 : ℤ) *
        tr π.PB.L (𝟙 _ ≫ π.β.hom.left) y (p.1.1 0) (q.1.1 0) ^ (-1 : ℤ) * _ * _)
  rw [cP]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_zpow, ofMul_pow]
  push_cast
  module
end GlobalTheory.ZH.TwSec
