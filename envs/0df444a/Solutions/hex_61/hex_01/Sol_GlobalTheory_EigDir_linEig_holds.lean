-- Prove2me | solution 1 for GlobalTheory.EigDir.linEig_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:23:50.707272+00:00
-- url     : https://prove2.me/submissions/22c554d8-79ed-4727-9102-a3713ecc09e9

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_90.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CoeffSingleLawAdd
import Definitions.hex_b3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GlobalBasisAlgebra
import Definitions.hex_34.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartDirectionsAreEigenvectors
import Theorems.hex_7f.hex_d1.Thm_GlobalTheory_EigDir_smT_combT
import Theorems.hex_ce.hex_92.Thm_GlobalTheory_EigDir_combT_zero
import Theorems.hex_2c.hex_8b.Thm_GlobalTheory_EigDir_combT_tan
import Theorems.hex_25.hex_29.Thm_GlobalTheory_EigDir_combT_eig
import Theorems.hex_86.hex_87.Thm_GlobalTheory_EigDir_smT_zero_jetTan
import Theorems.hex_2a.hex_df.Thm_GlobalTheory_EigDir_Tv_zero
import Theorems.hex_a4.hex_88.Thm_GlobalTheory_EigDir_Tv_add
import Theorems.hex_11.hex_b0.Thm_GlobalTheory_EigDir_localization_quotient_separated_dvd
import Theorems.hex_b2.hex_b3.Thm_GlobalTheory_EigDir_combT_add
import Theorems.hex_55.hex_fa.Thm_GlobalTheory_EigDir_combT_sum
import Theorems.hex_50.hex_72.Thm_GlobalTheory_EigDir_combT_Dt
import Theorems.hex_11.hex_4c.Thm_GlobalTheory_EigDir_Tv_act
import Theorems.hex_89.hex_2f.Thm_GlobalTheory_EigDir_embK_sep
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_4e.hex_9c.Thm_GlobalTheory_FrameTangent_isCombAtG_iff
import Theorems.hex_15.hex_60.Thm_GlobalTheory_FrameTangent_isTanAtG_of
import Theorems.hex_66.hex_7b.Thm_GlobalTheory_FrameTangent_smT_left
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open GlobalTheory GlobalTheory.EigDir
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.FrameTangent
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace GlobalTheory.EigDir
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H)
    (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)] (S : Type) [CommRing S] [Algebra c.F S]
    [Algebra ℚ S] (y : FrPt Xo c S) (C : ChartAt Xo c y) (a : 𝓞 E) (ℓ : Lt1 Dw) (i : Fin C.d),
    ∑ j, ReciprocityTheory.ChartRestriction.G.TB.dLin (C.B.A.act a) i j * C.uvec ℓ j = algebraMap c.F S (embK c ℓ.1 a) * C.uvec ℓ i := by
  intro E _ _ _ H Dw l Xo c _ S _ _ _ y C a ℓ i
  classical
  have h0T : Tv y C.x 0 = 1 := Tv_zero (C.chart.zero 1)
  have haddT : ∀ v w, Tv y C.x (v + w) = Tv y C.x v * Tv y C.x w := Tv_add C.B.G (C.chart.law 1)
  have hD : ∀ j, smT y.x 0 (Dt y C.x j) = 1 := fun j =>
    smT_zero_jetTan y.x ((0 : Fin 1), j) 0 (C.x 1) (C.chart.zero 1)
  let Y : Lt1 Dw → (overAt y.x (DualNumber S) ⟶ Xo.univ.t.G) := fun ℓ => combT y.x (Dt y C.x) (C.uvec ℓ)
  have hYl : ∀ ℓ, (Y ℓ).left = y.u ℓ.1 ℓ.2 := fun ℓ =>
    (isCombAtG_iff Xo.univ.t y.x (Dt y C.x) _ _).1 (C.chart.tan ℓ)
  have hYt : ∀ ℓ, smT y.x 0 (Y ℓ) = 1 := fun ℓ => combT_tan y.x _ hD _
  have hYe : ∀ ℓ (b : 𝓞 E), Y ℓ ≫ Xo.univ.t.act.act b = smT y.x (algebraMap c.F S (embK c ℓ.1 b)) (Y ℓ) := by
    intro ℓ b
    apply Over.OverMorphism.ext
    rw [Over.comp_left, smT_left, hYl]
    exact y.eig ℓ.1 ℓ.2 b
  let χ : (E →+* ℂ) → 𝓞 E → S := fun τ b => algebraMap c.F S (embK c τ b)
  have hsep : ∀ τ τ', τ ≠ τ' → ∃ b, IsUnit (χ τ b - χ τ' b) := by
    intro τ τ' hne
    obtain ⟨b, hb⟩ := embK_sep c τ τ' hne
    refine ⟨b, ?_⟩
    show IsUnit (algebraMap c.F S (embK c τ b) - algebraMap c.F S (embK c τ' b))
    rw [← map_sub]
    exact (isUnit_iff_ne_zero.2 (sub_ne_zero.2 hb)).map _

  have inj : ∀ p : Fin C.d → S, combT y.x (Dt y C.x) p = 1 → p = 0 := by
    intro p hp
    obtain ⟨b, hb, -⟩ := C.chart.basis p
    have hpb : p = ∑ ℓ, b ℓ • C.uvec ℓ := by
      funext j
      rw [← hb j, Finset.sum_apply]
      simp [smul_eq_mul]
    let W : (E →+* ℂ) → (overAt y.x (DualNumber S) ⟶ Xo.univ.t.G) := fun τ =>
      combT y.x (fun k : Fin (Dw.mult τ) => Y ⟨τ, k⟩) (fun k => b ⟨τ, k⟩)
    have hprod : ∏ τ ∈ Finset.univ, W τ = 1 := by
      rw [← hp, hpb, combT_sum y.x _ hD, Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun τ _ => ?_
      show ∏ k, smT y.x (b ⟨τ, k⟩) (Y ⟨τ, k⟩) = _
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [smT_combT]
      rfl
    have hWe : ∀ τ (b' : 𝓞 E), W τ ≫ Xo.univ.t.act.act b' = smT y.x (χ τ b') (W τ) := by
      intro τ b'
      have := Xo.univ.t.act.hom b'
      exact combT_eig y.x (fun k => Y ⟨τ, k⟩) (Xo.univ.t.act.act b') (χ τ b') (fun k => hYe ⟨τ, k⟩ b')
        (fun k => b ⟨τ, k⟩)
    have hWt : ∀ τ, smT y.x 0 (W τ) = 1 := fun τ => combT_tan y.x _ (fun k => hYt _) _
    have hW1 : ∀ τ, W τ = 1 := fun τ =>
      localization_quotient_separated_dvd y.x (fun b' => Xo.univ.t.act.act b') (fun b' => Xo.univ.t.act.hom b') χ hsep _ Finset.univ W rfl
        hWe hWt hprod τ (Finset.mem_univ τ)
    have hb0 : ∀ τ (k : Fin (Dw.mult τ)), b ⟨τ, k⟩ = 0 := by
      intro τ k
      have e : (fun k : Fin (Dw.mult τ) => (Y ⟨τ, k⟩).left) = y.u τ := funext fun k => hYl ⟨τ, k⟩
      have h1 : IsCombAt y.x (y.u τ) (fun k => b ⟨τ, k⟩) (W τ).left := by
        have := (isCombAtG_iff Xo.univ.t y.x (fun k : Fin (Dw.mult τ) => Y ⟨τ, k⟩) (fun k => b ⟨τ, k⟩)
          (W τ).left).2 rfl
        rw [e] at this
        exact this
      have h2 : IsCombAt y.x (y.u τ) 0 (W τ).left := by
        have := (isCombAtG_iff Xo.univ.t y.x (fun k : Fin (Dw.mult τ) => Y ⟨τ, k⟩) 0 (W τ).left).2
          (by rw [combT_zero y.x _ (fun k => hYt _), hW1 τ])
        rw [e] at this
        exact this
      have htan : IsTanAt y.x (W τ).left := isTanAtG_of (t := Xo.univ.t) (W τ) (hWt τ)
      have heig : IsEigAt c τ (W τ).left := by
        intro b'
        have := congrArg (fun f => f.left) (hWe τ b')
        simpa only [Over.comp_left, smT_left] using this
      have hu := (y.basis τ _ htan heig).unique h1 h2
      simpa using congrFun hu k
    rw [hpb]
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    obtain ⟨τ, k⟩ := ℓ
    rw [hb0 τ k, zero_smul]

  have e1 : Y ℓ ≫ Xo.univ.t.act.act a =
      combT y.x (Dt y C.x) (fun i => ∑ j, ReciprocityTheory.ChartRestriction.G.TB.dLin (C.B.A.act a) i j * C.uvec ℓ j) := by
    show combT y.x (Dt y C.x) (C.uvec ℓ) ≫ _ = _
    rw [combT_Dt h0T haddT, Tv_act a (C.B.A.act a) (C.chart.act 1 a), combT_Dt h0T haddT]
  have e2 : Y ℓ ≫ Xo.univ.t.act.act a =
      combT y.x (Dt y C.x) (fun i => algebraMap c.F S (embK c ℓ.1 a) * C.uvec ℓ i) := by
    rw [hYe, smT_combT]
  have hz := combT_add y.x (Dt y C.x) hD
    (fun i => ∑ j, ReciprocityTheory.ChartRestriction.G.TB.dLin (C.B.A.act a) i j * C.uvec ℓ j -
      algebraMap c.F S (embK c ℓ.1 a) * C.uvec ℓ i)
    (fun i => algebraMap c.F S (embK c ℓ.1 a) * C.uvec ℓ i)
  have hs : ((fun i => ∑ j, ReciprocityTheory.ChartRestriction.G.TB.dLin (C.B.A.act a) i j * C.uvec ℓ j -
      algebraMap c.F S (embK c ℓ.1 a) * C.uvec ℓ i) +
      fun i => algebraMap c.F S (embK c ℓ.1 a) * C.uvec ℓ i) =
      fun i => ∑ j, ReciprocityTheory.ChartRestriction.G.TB.dLin (C.B.A.act a) i j * C.uvec ℓ j := by
    funext i
    simp
  rw [hs, ← e1, e2] at hz
  have hd := inj _ (mul_eq_right.1 hz.symm)
  have := congrFun hd i
  simpa [sub_eq_zero] using this
end GlobalTheory.EigDir
