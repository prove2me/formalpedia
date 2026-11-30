-- Prove2me | solution 1 for GlobalTheory.ahFrame_factor_eq_negOnePow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:33:02.25402+00:00
-- url     : https://prove2.me/submissions/b25481d6-3c29-49d6-b2c2-964e75f041a6

import Mathlib
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_55.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_IsOrth
import Definitions.hex_78.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_TripleProductTorusPeriodicBounded
import Definitions.hex_62.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_AhFrameFactorEqNegOnePowRiemannForm
import Theorems.hex_c6.hex_f4.Thm_GlobalTheory_FrameSign_prod_factor_eq_one
import Theorems.hex_56.hex_27.Thm_GlobalTheory_FrameSign_factor_add
import Theorems.hex_08.hex_9e.Thm_P2M_GlobalTheory_FrameSign_exists_period_norm_le__bfd59c5632dd
import Theorems.hex_fe.hex_03.Thm_GlobalTheory_FrameSign_val_iso_linComb
import Theorems.hex_93.hex_79.Thm_GlobalTheory_FrameSign_hol_slice
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ff.hex_8c.Thm_GlobalTheory_CubeValues_le_preimage_inf
import Theorems.hex_fd.hex_9c.Thm_GlobalTheory_CubeValues_le_preimage_wchart
import Theorems.hex_68.hex_5c.Thm_GlobalTheory_CubeValues_val_unit_ne_zero
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_3b.hex_c4.Thm_GlobalTheory_SelfCube_exists_chart
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_a7.hex_af.Thm_P2M_GlobalTheory_valAt__rules_bb0546efa0f1
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree GlobalTheory.EtaForm GlobalTheory.EtaAn GlobalTheory.ArcQ
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory.FrameSign GlobalTheory.CubeValues
namespace GlobalTheory
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (σ : KA l →+* ℂ) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (Fu : FamilyUnif Xo σ ty) (i : Fin Fu.n) (Pm : (Fu.Di i).La →+ (Fin g → ℂ)) (Hm : Matrix (Fin g) (Fin g) ℂ) (χl : (Fin g → ℂ) → ℂ) (fr : Xo.univ.t.PP.L.ι → (Fin g → ℂ) → ℂ), IsPeriod (Fu.Di i) ty Pm → AHFrame Fu i Pm Hm χl fr → ∀ a, χl (Pm a) = ((Int.negOnePow ((Fu.Di i).EF a (H.w0 • a)) : ℤˣ) : ℤ) := by
  intro E _ _ _ H Dw l Xo σ g ty Fu i Pm Hm χl fr hP hF a
  obtain ⟨hH, -, him, hd, hne, hc, -, hf⟩ := hF
  obtain ⟨R, hR⟩ := exists_period_norm_le' Pm hP.2.2.1 hP.2.2.2.1
  obtain ⟨w, hw⟩ := Xo.univ.t.prim
  have hch : ∀ z, ∃ j, ⊤ ≤ (Fu.ex i Pm z).left ⁻¹ᵁ Xo.univ.t.PP.L.U j := fun z =>
    PullHermitian.exists_chart _ Xo.univ.t.PP.isLB
  have hex : ∀ b z, Fu.ex i Pm (z + Pm b) = Fu.ex i Pm z := fun b z => by
    rw [Fu.ex_add i Pm hP, (Fu.ex_ker i Pm hP (Pm b)).2 ⟨b, rfl⟩, _root_.mul_one]
  have hhol : ∀ (U : Xo.univ.t.G.left.Opens) (f : Γ(Xo.univ.t.G.left, U)),
      IsOpen {z | ⊤ ≤ (Fu.ex i Pm z).left ⁻¹ᵁ U} ∧
      DifferentiableOn ℂ (fun z => valAt' (Fu.ex i Pm z).left U f) {z | ⊤ ≤ (Fu.ex i Pm z).left ⁻¹ᵁ U} :=
    hol_slice (fun z => (Fu.ex i Pm z).left) (Fu.hol i 0 Set.univ (fun _ => Pm) isOpen_univ
      ⟨fun _ _ => hP, fun _ => differentiableOn_const _⟩).2
  let Wl : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ) :=
    LinearMap.pi fun k => ty k (H.w0 : E) • LinearMap.proj k
  have hWl : ∀ z, Fu.ex i Pm (Wl z) = Fu.ex i Pm z ≫ Xo.univ.t.act.act H.w0 := fun z =>
    Fu.ex_lin i Pm hP H.w0 z
  have hWP : ∀ b, Wl (Pm b) = Pm (H.w0 • b) := fun b => funext fun k => (hP.1 H.w0 b k).symm
  let lam0 : Finset (Fin 2) → (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ) := fun I => ∑ s ∈ I, ![LinearMap.id, Wl] s
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have l0 : ∀ z, lam0 ∅ z = 0 := fun z => by simp [lam0]
  have l1 : ∀ z, lam0 {0} z = z := fun z => by simp [lam0]
  have l2 : ∀ z, lam0 {1} z = Wl z := fun z => by simp [lam0]
  have l3 : ∀ z, lam0 {0, 1} z = z + Wl z := fun z => by simp [lam0]
  have hlam0 : ∀ I z, (Fu.ex i Pm z).left ≫
      (psum Xo.univ.t.G ![𝟙 Xo.univ.t.G, Xo.univ.t.act.act H.w0] I).left = (Fu.ex i Pm (lam0 I z)).left := by
    intro I z
    rw [← Over.comp_left]
    congr 1
    have h0 : Fu.ex i Pm 0 = 1 := (Fu.ex_ker i Pm hP 0).2 (zero_mem _)
    have hI : I ∈ ({∅, {0}, {1}, {0, 1}} : Finset (Finset (Fin 2))) := huniv ▸ Finset.mem_univ I
    simp only [Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl | rfl | rfl
    · rw [l0, h0]
      exact MonObj.comp_one _
    · rw [l1]
      change _ ≫ (𝟙 Xo.univ.t.G * 1) = _
      simp
    · rw [l2, hWl]
      change _ ≫ (Xo.univ.t.act.act H.w0 * 1) = _
      simp
    · rw [l3, Fu.ex_add i Pm hP, hWl]
      change _ ≫ (𝟙 Xo.univ.t.G * (Xo.univ.t.act.act H.w0 * 1)) = _
      simp [MonObj.comp_mul]
  have hwc : ∀ (J : ULift.{0} (Finset (Fin 2)) → Xo.univ.t.PP.L.ι) z,
      (∀ I, ⊤ ≤ (Fu.ex i Pm (lam0 I.down z)).left ⁻¹ᵁ Xo.univ.t.PP.L.U (J I)) →
      ⊤ ≤ (Fu.ex i Pm z).left ⁻¹ᵁ Xo.univ.t.PP.L.wchart (fun I : ULift.{0} (Finset (Fin 2)) =>
        (psum Xo.univ.t.G ![𝟙 Xo.univ.t.G, Xo.univ.t.act.act H.w0] I.down).left) J := fun J z h =>
    (le_preimage_wchart _ _ _ _).2 fun I => by rw [hlam0]; exact h I
  have key := prod_factor_eq_one (K := Option (ULift.{0} (Finset (Fin 2)))) hR hH χl
    (fun j => {z | ⊤ ≤ (Fu.ex i Pm z).left ⁻¹ᵁ Xo.univ.t.PP.L.U j}) (fun j => (hhol _ 0).1) hch
    (by
      rintro _ ⟨b, rfl⟩ j z hz
      simpa only [Set.mem_setOf_eq, hex] using hz)
    fr (fun j j' z => valAt' (Fu.ex i Pm z).left (Xo.univ.t.PP.L.U j ⊓ Xo.univ.t.PP.L.U j')
        (Xo.univ.t.PP.L.g j j').val) hd hne
    (fun j j' z hz hz' => hc j j' z ((le_preimage_inf _ _ _).2 ⟨hz, hz'⟩))
    (by
      rintro _ ⟨b, rfl⟩
      obtain ⟨j, -⟩ := hch 0
      exact (hf b j 0).1)
    (by
      rintro _ ⟨b, rfl⟩ j z hz
      exact (hf b j z).2 hz)
    (fun k => k.elim (-1) fun I => (-1) ^ (2 - I.down.card))
    (fun k => k.elim LinearMap.id fun I => lam0 I.down)
    (by
      rintro _ ⟨b, rfl⟩ (_ | ⟨I⟩)
      · exact ⟨b, rfl⟩
      · refine ⟨∑ s ∈ I.down, ![b, H.w0 • b] s, ?_⟩
        simp only [lam0, Option.elim, map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun s _ => ?_
        fin_cases s
        · rfl
        · exact (hWP b).symm)
    (fun j z => valAt' (Fu.ex i Pm z).left _ (w.s (fun I => j (some I), j none)).val)
    (fun j => (hhol _ _).2.mono fun z hz =>
      (le_preimage_inf _ _ _).2 ⟨hwc _ z fun I => hz (some I), hz none⟩)
    (fun j z hz => val_unit_ne_zero _ valAt'_rules
      ((le_preimage_inf _ _ _).2 ⟨hwc _ z fun I => hz (some I), hz none⟩) _)
    (fun j j' z hz hz' => by
      refine (val_iso_linComb _ _ _ _ w hw _ _ _ _ (hwc _ z fun I => hz (some I))
        (hwc _ z fun I => hz' (some I)) (hz none) (hz' none)).trans ?_
      rw [Fintype.prod_option]
      simp only [hlam0]
      rfl)
    (by
      rintro _ ⟨b, rfl⟩ j z
      simp only [hex])
    (Pm a) ⟨a, rfl⟩
  have hadd : ∀ b b', χl (Pm (b + b')) =
      χl (Pm b) * χl (Pm b') * ((Int.negOnePow ((Fu.Di i).EF b b') : ℤˣ) : ℤ) := fun b b' => by
    obtain ⟨j, hj⟩ := hch 0
    have hj' : ⊤ ≤ (Fu.ex i Pm (Pm b)).left ⁻¹ᵁ Xo.univ.t.PP.L.U j := by
      rw [← zero_add (Pm b), hex]; exact hj
    have h3 := (hf (b + b') j 0).2 hj
    rw [map_add] at h3 ⊢
    exact factor_add hH (fr j) _ _ _ _ _ _ (him b b') (hne j 0 hj) ((hf b j 0).2 hj) ((hf b' j _).2 hj') h3
  have hn : ∀ b, χl (Pm b) ≠ 0 := fun b => by
    obtain ⟨j, -⟩ := hch 0
    exact norm_ne_zero_iff.1 (by rw [(hf b j 0).1]; exact one_ne_zero)
  have h0 : χl 0 = 1 := by
    have := hadd 0 0
    have n0 := hn 0
    simp only [add_zero, map_zero, Int.negOnePow_zero, Units.val_one, Int.cast_one, _root_.mul_one] at this n0
    exact (mul_eq_left₀ n0).1 this.symm
  rw [Fintype.prod_option] at key
  simp only [Option.elim] at key
  rw [Fintype.prod_equiv Equiv.ulift
    (fun I : ULift.{0} (Finset (Fin 2)) => χl (lam0 I.down (Pm a)) ^ ((-1 : ℤ) ^ (2 - I.down.card)))
    (fun I : Finset (Fin 2) => χl (lam0 I (Pm a)) ^ ((-1 : ℤ) ^ (2 - I.card))) (fun I => rfl), huniv,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton, l0, l1, l2, l3, hWP, ← map_add, hadd, h0] at key
  have c01 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  have n1 := hn a
  have n2 := hn (H.w0 • a)
  rw [c01] at key
  generalize (((Int.negOnePow ((Fu.Di i).EF a (H.w0 • a)) : ℤˣ) : ℤ) : ℂ) = s at key ⊢
  norm_num at key
  field_simp at key
  exact key.symm
end GlobalTheory
