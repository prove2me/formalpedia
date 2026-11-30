-- Prove2me | solution 1 for GlobalTheory.AlphaPair.DegenDir.cubWeil_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:53:39.274029+00:00
-- url     : https://prove2.me/submissions/2a9cfbd5-df13-44f7-8c36-af06bbe811b4

import Mathlib
import Definitions.hex_ca.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubWeilOfInjective
import Definitions.hex_01.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AddPCvOfAddMod
import Definitions.hex_34.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EvalPowerSeriesEqOneOfTwoAxesStatement
import Definitions.hex_64.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EvPFirstOrderOfEqOne
import Definitions.hex_e3.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_NotNondegenerateOfDegenerateSeriesDirection
import Theorems.hex_6d.hex_97.Thm_GlobalTheory_AlphaPair_DegenDir_telescope_eq_one
import Theorems.hex_24.hex_3e.Thm_GlobalTheory_AlphaPair_DegenDir_pair_mem
import Theorems.hex_2a.hex_4f.Thm_GlobalTheory_AlphaPair_DegenDir_mult_mem
import Theorems.hex_d5.hex_ee.Thm_GlobalTheory_AlphaPair_DegenDir_evalPoints_coboundary
import Theorems.hex_49.hex_12.Thm_GlobalTheory_AlphaPair_DegenDir_pt_mult
import Theorems.hex_a8.hex_80.Thm_GlobalTheory_AlphaPair_IsAlpha_map
import Theorems.hex_ad.hex_ab.Thm_GlobalTheory_AlphaPair_evalPoints_first_order_of_eq_one
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_86.hex_8f.Thm_GlobalTheory_T_evalPowerSeries_eq_one_of_two_axes
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt addOf)
open ReciprocityTheory.PGsh.Be2 (nEval)
open GlobalTheory.UU (CubWeil)
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.FormalSeriesBounds IsLocalRing GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.AlphaPair GlobalTheory.AlphaPair.DegenDir
variable {S : Scheme.{0}} {Ω : Type} [Field Ω] {s : Sp Ω ⟶ S} {G : Over S} [GrpObj G] {d : ℕ}
  {F : Fin d → PS Ω 2 d} {P : PtFam s G d}
namespace GlobalTheory.AlphaPair.DegenDir
theorem _root_.solution [IsCommMonObj G] {L : RigLB G} {c : CubicalStr G L} {p : ℕ} [CharP Ω p] {ph1 ph2 : PS Ω 3 d}
    (hF : ∀ j, MvPowerSeries.constantCoeff (F j) = 0)
    (h₁ : ev (n := 2) ![0, pt Ω d 0, pt Ω d 1] ph1 = 1) (h₂ : ev (n := 2) ![pt Ω d 0, 0, pt Ω d 1] ph1 = 1)
    (h₃ : ev (n := 2) ![0, pt Ω d 0, pt Ω d 1] ph2 = 1) (hL : IsPtLaw s G F P) (hU : IsPtUniv s G P)
    (hC : IsPtCube s G c F ph1 ph2 P) {u : Fin d → Ω} {f : PS Ω 1 d}
    (hf : c2 ph2 u = ev (n := 2) ![addOf F (pt Ω d 0) (pt Ω d 1)] f - ev (n := 2) ![pt Ω d 0] f -
      ev (n := 2) ![pt Ω d 1] f)
    {A : Type} [CommRing A] [Algebra Ω A] (π : A →ₐ[Ω] Ω) (hπ : IsNilpotent (RingHom.ker π)) {e : A} (he : e ^ 2 = 0)
    {b : Fin d → A} (hb : ∀ j, IsNilpotent (b j)) (hx : P A (fun j => u j • e) ^ p = 1) (hy : P A b ^ p = 1) :
    CubWeil c p (P A fun j => u j • e) (P A b) 1 := by
  refine ⟨hx, hy, fun z J hJ => ?_⟩
  obtain ⟨w, hw⟩ := hC A _ hπ z J hJ
  set a : Fin d → A := fun j => u j • e with hadef
  have hker : ∀ x : A, IsNilpotent x → x ∈ RingHom.ker π := fun x hx => (hx.map π).eq_zero
  have hen : ∀ x ∈ Ideal.span {e}, IsNilpotent x := fun x hx => by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    exact ⟨2, by rw [mul_pow, he, mul_zero]⟩
  have hae : ∀ j, a j ∈ Ideal.span {e} := fun j => by
    simp only [hadef, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have ha : ∀ j, IsNilpotent (a j) := fun j => hen _ (hae j)
  have hn : ∀ {v : Fin d → A}, (∀ j, IsNilpotent (v j)) → ∀ i j, IsNilpotent (mult F v i j) := fun hv i =>
    mult_mem (I := nilradical A) hF (fun _ h => h) hv i
  have h0 : ∀ {v : Fin d → A}, (∀ j, IsNilpotent (v j)) → P A v ^ p = 1 → mult F v p = mult F v 0 := fun hv h =>
    (hU A π hπ).1 _ (hn hv p) ((pt_mult hF hL hv p).trans h)
  let ρ : A →+* (overAt s A).left.presheaf.stalk z :=
    (((overAt s A).left.presheaf.germ ⊤ z trivial).hom).comp (toΓ A)
  have hρ : ∀ r : A, gs (𝟙 (overAt s A).left) z ⊤ (toΓ A r) = ρ r := fun r => gs_eq _ z ⊤ trivial _
  have hp : ((p : ℕ) : (overAt s A).left.presheaf.stalk z) = 0 := by
    rw [← map_natCast (ρ.comp (algebraMap Ω A)), CharP.cast_eq_zero, map_zero]
  have e₁ := telescope_eq_one (cubV c z J) (P A a) (P A b) (fun i => w (mult F a i) b) (w a b) 0 (by simp) 0 0
    (fun i => by
      have := (hw (mult F a i) a b (fun j => hker _ (hn ha i j)) (fun j => hker _ (ha j))
        (fun j => hker _ (hb j))).1
      rw [pt_mult hF hL ha, T.evalPowerSeries_eq_one_of_two_axes Ω d ph1 h₁ h₂ A e he _ _ _ (mult_mem hF hen hae i) hae hb, hρ, map_one] at this
      rw [zero_mul, add_zero]
      exact this) p hp (by rw [h0 ha hx]) rfl
  have e₂ := telescope_eq_one (cubV c z J) (P A b) (P A a) (fun i => w a (mult F b i)) (w a b) (ρ e)
    (by rw [← map_pow, he, map_zero]) (fun i => ρ (evP ![mult F b i] f)) (ρ (evP ![b] f))
    (fun i => by
      have := (hw a (mult F b i) b (fun j => hker _ (ha j)) (fun j => hker _ (hn hb i j))
        (fun j => hker _ (hb j))).2
      rw [pt_mult hF hL hb, evalPoints_first_order_of_eq_one Ω d ph2 h₃ A e he u _ _ (hn hb i) hb, hρ, hf,
        evalPoints_coboundary hF (pair_mem (I := nilradical A) (hn hb i) hb), map_add, map_one, map_mul, map_sub,
        map_sub] at this
      exact this) p hp (by rw [h0 hb hy]) (by rw [h0 hb hy])
  rw [map_one, _root_.one_mul]
  exact mul_right_cancel (e₁.trans e₂.symm)
end GlobalTheory.AlphaPair.DegenDir
