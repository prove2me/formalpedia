-- Prove2me | solution 1 for GlobalTheory.BdSec.exists_snc_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:15:55.312043+00:00
-- url     : https://prove2.me/submissions/6f9f089d-3c92-4ba7-90d4-8e344c5a2fca

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_01.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorPotentialIsSNCBoundary
import Definitions.hex_a4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothRatioOfLocalGenerators
import Definitions.hex_33.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncComponentsLocalSnc
import Definitions.hex_24.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSncPullbackSmooth
import Definitions.hex_1e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorNormPullbackComponent
import Definitions.hex_ea.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentProjectionSmoothStatement
import Definitions.hex_37.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPotentialOfMetricExists
import Theorems.hex_ab.hex_ce.Thm_GlobalTheory_BdSec_isSection_wSec
import Theorems.hex_00.hex_bd.Thm_GlobalTheory_BdSec_generic_notMem
import Theorems.hex_3a.hex_c7.Thm_GlobalTheory_BdSec_isSNC_wSec
import Theorems.hex_3d.hex_80.Thm_GlobalTheory_BdSec_exists_met
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_dc.hex_3e.Thm_GlobalTheory_DivSec_isAlgAtlas_algAtlas
import Theorems.hex_8e.hex_41.Thm_GlobalTheory_DivSec_isPotential_pullback
import Theorems.hex_56.hex_d2.Thm_GlobalTheory_DivSec_isSNC_pullback
import Theorems.hex_33.hex_c6.Thm_GlobalTheory_DivSec_isSection_pullback
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_IsPolynomialFunction_continuous
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_PullInt_alg
import Theorems.hex_4a.hex_18.Thm_GlobalTheory_ThetaMul_alg
import Theorems.hex_03.hex_15.Thm_GlobalTheory_UU_SymSec_alg
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
open GlobalTheory GlobalTheory.BdSec
namespace GlobalTheory.BdSec
theorem _root_.solution {F : Type} [Field F] [NumberField F] {Y : Var F} {e : ℕ} {M : Man e} (I : ManIs M Y)
    (a : Fin (M.n + 1)) {m : ℕ} {C : Fin m → Closeds Y.X} {n : Fin m → Pts Y (I.ε a) → ℝ} (hdim : Y.dim = e)
    (hsnc : ∀ y : Y.X, LSncAt Y.X C y) (hn : ∀ i, IsDivNorm (Y.an (I.ε a)) (C i) (n i)) {mu : Fin m → ℕ} {Δ : Y.Dv}
    (hΔ : ∀ y : Y.X, ∃ (g : Y.Fnˣ) (r : Y.X.presheaf.stalk y), Δ.IsEqn y g ∧ algebraMap _ Y.X.functionField r = (g : Y.Fn) ∧
      Ideal.span {r} = ∏ i, stalkId (Scheme.IdealSheafData.vanishingIdeal (C i)) y ^ mu i) :
    ∃ (μ : (cxSt F).Met Y (I.ε a) Δ) (L : LocPot (M.X a)) (s : M.X a → M.X a → ℂ), IsPot (I.pt a) μ L ∧
      IsPotential (M.A a) L ∧ IsSection (M.A a) L s ∧ IsSNC (M.A a) L s mu fun i => {z | under (I.pt a z) ∈ C i} := by
  subst hdim
  have hA : DivSec.ChartsAlg (M.A a) (I.pt a) := I.alg a
  have hB := DivSec.isAlgAtlas_algAtlas hA
  obtain ⟨h₁, μ, h₂⟩ := exists_met hn hΔ hB (generic_notMem hsnc)
  exact ⟨μ, (wPot hn mu).pullback (I.pt a) (I.pt a).continuous, fun x w => wSec hn mu (I.pt a x) (I.pt a w),
    fun x => h₂ (I.pt a x) |>.imp fun f hf y hy => hf (I.pt a y) hy, DivSec.isPotential_pullback hA h₁,
    DivSec.isSection_pullback hA (isSection_wSec hn mu hB), DivSec.isSNC_pullback hA (isSNC_wSec hn mu hB hsnc)⟩
end GlobalTheory.BdSec
