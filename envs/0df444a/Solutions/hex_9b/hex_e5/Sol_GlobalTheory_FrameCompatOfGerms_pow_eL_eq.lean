-- Prove2me | solution 1 for GlobalTheory.FrameCompatOfGerms.pow_eL_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:08:10.573212+00:00
-- url     : https://prove2.me/submissions/4bb1ebe4-9594-41a2-8c6a-7ab71b34c984

import Mathlib
import Definitions.hex_4c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBiextDictionarySecondPartialLaw
import Definitions.hex_97.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjBySmoothIsProperGeometricallyIntegral
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_08.hex_55.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDPf
import Definitions.hex_7b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NilpotentSubOrigin
import Theorems.hex_2c.hex_b9.Thm_GlobalTheory_FrameCompatOfGerms_trunc_psJet
import Theorems.hex_09.hex_59.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_jBase_trunc
import Theorems.hex_3e.hex_19.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_pullSec_stalk
import Theorems.hex_d0.hex_2d.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_val_genPowG
import Theorems.hex_a7.hex_ad.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_value_stalk
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_ac.hex_6c.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtThreePoints
import Theorems.hex_3c.hex_3f.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtTwoPoints
import Theorems.hex_10.hex_31.Thm_GlobalTheory_FrameBiextId_sq_ac
import Theorems.hex_74.hex_b4.Thm_GlobalTheory_FrameBiextId_sq_gen
import Theorems.hex_3f.hex_26.Thm_GlobalTheory_mem_nonzeroLocus_iff_pull
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_70.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_comp
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtThreePoints
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtTwoPoints
attribute [local simp] GlobalTheory.FrameBiextId.sq_ac
attribute [local simp] GlobalTheory.FrameBiextId.sq_gen
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameCompatOfGerms
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.H1 Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun GlobalTheory.FrameBiextId
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt FGLaw)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} {t : SAB H X0}
variable {S : Type} [CommRing S] {x0 : Sp S ⟶ X0} {d n : ℕ} {x : ∀ m, jOG x0 d m 1 ⟶ t.G}
namespace GlobalTheory.FrameCompatOfGerms
theorem _root_.solution (hx : ∀ m, tr x0 d m 1 ≫ x (m + 1) = x m) {act : 𝓞 E → Pt S 1 d} {e : ∀ m, FrTyG t x0 d x m}
    {wP : PrimTyG t} {k : ℕ} {F : LB.Sec (LPow t.G t.PP.L k (Over.mk x0))} {f : PS S 1 d}
    (hf : IsGermG t x0 d x act e wP k F f) (m : ℕ) {Z : Scheme.{0}} (r : Z ⟶ (jOG x0 d m 1).left) {z : Z}
    {J : (Z ⟶ t.G.left) → t.PP.L.ι} (hJ : Good t.PP.L z J)
    (hz : ((r ≫ (ptSecT t.G (x m)).left) ≫ (jBaseG x0 d m 1 ▷ t.G).left) z ∈ nonzeroLocus F) :
    val (eLG t x0 d x act e wP (m + 1)) (r ≫ (tr x0 d m 1).left) z J ^ k = val (eLG t x0 d x act e wP m) r z J ^ k := by
  have hL := t.PP.isLB
  obtain ⟨F₀, τ₀, p₀, c₀, v₀⟩ := hf m
  obtain ⟨F₁, τ₁, p₁, c₁, v₁⟩ := hf (m + 1)
  have hρx : (r ≫ (tr x0 d m 1).left) ≫ (x (m + 1)).left = r ≫ (x m).left := by
    rw [Category.assoc, ← Over.comp_left, hx m]
  obtain ⟨i, hi⟩ : ∃ i, J (r ≫ (x m).left) = i := ⟨_, rfl⟩
  have mem : ∀ {Y : Scheme.{0}} (a : Z ⟶ Y) (b : Y ⟶ t.G.left), a ≫ b = r ≫ (x m).left →
      a z ∈ LB.wchart t.PP.L (fun _ : Fin 1 => b) (fun _ => i) := fun a b e => Set.mem_iInter.2 fun _ => by
    have := hJ (r ≫ (x m).left)
    rw [hi, ← e] at this
    exact this
  have hps : ∀ m, (ptSecT t.G (x m)).left ≫ (snd (jOG x0 d m 1) t.G).left = (x m).left := fun m => by
    rw [← Over.comp_left, ptSecT, lift_snd]
  have e0 := value_stalk t.G t.PP.L hL (k : ℤ) v₀ r z (fun _ => i) (mem _ _ rfl)
  have e1 := value_stalk t.G t.PP.L hL (k : ℤ) v₁ (r ≫ (tr x0 d m 1).left) z (fun _ => i) (mem _ _ hρx)
  have l0 := pullSec_stalk t.G t.PP.L (k : ℤ) p₀ (r ≫ (ptSecT t.G (x m)).left) z (fun _ => i)
    (mem _ _ (by rw [Category.assoc, hps]))
  have l1 := pullSec_stalk t.G t.PP.L (k : ℤ) p₁ ((r ≫ (tr x0 d m 1).left) ≫ (ptSecT t.G (x (m + 1))).left) z
    (fun _ => i) (mem _ _ (by rw [Category.assoc, hps, hρx]))
  have hmor : (r ≫ (ptSecT t.G (x m)).left) ≫ (jBaseG x0 d m 1 ▷ t.G).left =
      ((r ≫ (tr x0 d m 1).left) ≫ (ptSecT t.G (x (m + 1))).left) ≫ (jBaseG x0 d (m + 1) 1 ▷ t.G).left := by
    simp only [Category.assoc, ← Over.comp_left]
    refine congrArg (fun f => r ≫ Over.Hom.left f) ?_
    simp only [ptSecT, lift_whiskerRight, comp_lift, Category.id_comp]
    rw [jBase_trunc, hx m]
  have hu := (mem_nonzeroLocus_iff_pull F _ z (k := fun _ => i) (mem _ _ (by
    rw [Category.assoc, ← Over.comp_left, whiskerRight_snd, Category.assoc, hps]))).1 hz
  have hv : gs (r ≫ (tr x0 d m 1).left) z ⊤ (toΓ _ (psJet (m + 1) f)) = gs r z ⊤ (toΓ _ (psJet m f)) := by
    rw [← trunc_psJet m f]
    exact cst_comp r ((jetTrunc : Jet S (Fin 1 × Fin d) (m + 1) →ₐ[S] Jet S (Fin 1 × Fin d) m) :
      Jet S (Fin 1 × Fin d) (m + 1) →+* Jet S (Fin 1 × Fin d) m) z _
  have h0 := l0.symm.trans e0
  have h1 := ((congrArg (fun q => gs q z _ (F.f (fun _ => i))) hmor).trans (l1.symm.trans e1)).trans
    (congrArg (· * _) hv)
  have hw := isUnit_of_mul_isUnit_left ((congrArg IsUnit h0).mp hu)
  have h2 := Units.ext (hw.mul_left_cancel (h1.symm.trans h0))
  exact (val_genPowG t _ _ _ k _ z J).symm.trans ((val_corr hJ c₁ _).symm.trans
    ((val_of τ₁ _ z J (fun _ => i) fun _ => by rw [hρx]; exact hi).trans (h2.trans
      ((val_of τ₀ r z J (fun _ => i) fun _ => hi).symm.trans ((val_corr hJ c₀ _).trans (val_genPowG t _ _ _ k _ z J))))))
end GlobalTheory.FrameCompatOfGerms
