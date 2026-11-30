-- Prove2me | solution 1 for GlobalTheory.ChartPush.nab_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T18:36:09.834783+00:00
-- url     : https://prove2.me/submissions/05bcaae5-3983-45f2-a4db-b5714adc96e8

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAdjointnessSeriesOfFrames
import Definitions.hex_08.hex_55.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDPf
import Definitions.hex_77.hex_6c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBCNab
import Definitions.hex_05.hex_68.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PrimUniqPf
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_be.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNatCastSmulCoeffIsIntegral
import Definitions.hex_e7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicValuesInvariantUniversalEndomorphism
import Theorems.hex_84.hex_b4.Thm_GlobalTheory_ChartPush_exists_chart_push
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_ChartPush_chartVal_smul
import Theorems.hex_e5.hex_b3.Thm_GlobalTheory_exists_natCast_smul_mem_harmA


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChartPush
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X X' : Scheme.{0}} {t : SAB H X}
  {t' : SAB H X'} {ρ : X' ⟶ X} (ν : SABMap t' t ρ)
variable {ν} {w : LB.Iso t'.PP.L (t.PP.L.pull ν.cm.F)}
variable {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)]
  {S : Type} [CommRing S] [Algebra c.F S] [Algebra ℚ S]
namespace GlobalTheory.ChartPush
theorem _root_.solution (hG : GlobalFnsSt) (hC : ChartIndepSt2) {nab : NabV Xo c} (hn : IsNab Xo c nab) {ρ : Xo.X ⟶ Xo.X}
    (ν : SABMap Xo.univ.t Xo.univ.t ρ) {y y' : FrPt Xo c S}
    {pm : Gx y.x ⟶ Gx y'.x} {w : LB.Iso Xo.univ.t.PP.L (Xo.univ.t.PP.L.pull ν.cm.F)} (h0 : y'.x = y.x ≫ ρ)
    (p₁ : pm ≫ (fst (Over.mk y'.x) Xo.univ.t.G).left = (fst (Over.mk y.x) Xo.univ.t.G).left)
    (p₂ : pm ≫ (snd (Over.mk y'.x) Xo.univ.t.G).left = (snd (Over.mk y.x) Xo.univ.t.G).left ≫ ν.φ)
    (hw : CubIso ν w) (hu : ∀ τ i, y'.u τ i = y.u τ i ≫ ν.φ) {n : ℕ} {a : (E →+* ℂ) × ℕ → ℕ}
    {P : MvPolynomial (LtN Dw n) c.F}
    (hP : P ∈ HHa Dw.mult n c.F ComplexEmbedding.conjugate (InPsi H) (fun τ i => a (τ, i))) (k : ℕ) (b : ℤ)
    (hb : b = k) (F : Fin n → LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L b (ptO Xo y.x)))
    (F' : Fin n → LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L b (ptO Xo y'.x)))
    (hF : ∀ i (Z : Scheme.{0}) (r : Z ⟶ Gx y.x) (z : Z) J J', Good Xo.univ.t.PP.L z J → Good Xo.univ.t.PP.L z J' →
      sv Xo.univ.t (F' i) (r ≫ pm) z J =
        (om w z J J' (r ≫ (snd (Over.mk y.x) Xo.univ.t.G).left) ^ k).val * sv Xo.univ.t (F i) r z J') :
    ∑ m ∈ P.support, algebraMap c.F S (P.coeff m) * ∏ i, nab y' b (F' i) (colOf m i) =
      ∑ m ∈ P.support, algebraMap c.F S (P.coeff m) * ∏ i, nab y b (F i) (colOf m i) := by
  subst hb
  obtain ⟨C, hex, hpin⟩ := hn.2 S y
  obtain ⟨C', hex', hpin'⟩ := hn.2 S y'
  choose f hf using fun i => hex k (F i)
  choose f' hf' using fun i => hex' k (F' i)
  obtain ⟨x, e, h₁, h₂, h₃, h₄⟩ := exists_chart_push hG ν h0 p₁ p₂ hw hu C
  let C₁ : ChartAt Xo c y' := ⟨C.d, C.B, C.uvec, x, e, C.wP, C.h, h₁, h₂, C.prim, C.gauge, h₃⟩
  obtain ⟨N, hN, hNP, hsupp⟩ := GlobalTheory.exists_natCast_smul_mem_harmA E H Dw l c a n P hP
  have key := hC E H Dw l Xo c hn.1 S y' C' C₁ k n F' f' f hf' (fun i => h₄ k (F i) (F' i) (hF i) _ (hf i)) a _ hNP
  rw [chartVal_smul _ _ _ _ _ hsupp, chartVal_smul _ _ _ _ _ hsupp] at key
  have hunit : IsUnit (algebraMap c.F S (N : c.F)) := (IsUnit.mk0 _ (Nat.cast_ne_zero.2 hN.ne')).map _
  have key' := hunit.mul_left_cancel key
  have e₁ : ∀ m, ∏ i, nab y k (F i) (colOf m i) =
      ∏ i, C.B.nabVal S C.h H.w0 k (f i) C.uvec (MvPolynomial.monomial (colOf m i) 1) := fun m =>
    Finset.prod_congr rfl fun i _ => hpin k (F i) (f i) (hf i) (colOf m i)
  have e₂ : ∀ m, ∏ i, nab y' k (F' i) (colOf m i) =
      ∏ i, C'.B.nabVal S C'.h H.w0 k (f' i) C'.uvec (MvPolynomial.monomial (colOf m i) 1) := fun m =>
    Finset.prod_congr rfl fun i _ => hpin' k (F' i) (f' i) (hf' i) (colOf m i)
  simp only [e₁, e₂]
  exact key'
end GlobalTheory.ChartPush
