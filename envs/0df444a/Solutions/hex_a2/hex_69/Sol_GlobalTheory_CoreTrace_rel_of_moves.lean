-- Prove2me | solution 1 for GlobalTheory.CoreTrace.rel_of_moves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:11:26.417419+00:00
-- url     : https://prove2.me/submissions/4c46af83-a9db-40f2-9191-d426ed95f214

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_8c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_InZhIffKillsAdapted
import Definitions.hex_57.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_EqOfSqEqOfOdd
import Definitions.hex_79.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniqueSymmetricTranslateOddLevel
import Definitions.hex_6c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SumSupportCMul
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ReachedSectionRegularOnIntegralModelStatement
import Definitions.hex_87.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralChartFormalBiextensionGaugeBoundStatement
import Definitions.hex_9c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpecStatement
import Definitions.hex_44.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SplitKernelFormalGroupOfRationalTorsionStatement
import Definitions.hex_5d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_KillsFormalPointsIffMemCoordinateKernelStatement
import Definitions.hex_17.hex_61.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SumHarmonicValuesFormalKernelSimilitudeStatement
import Definitions.hex_3d.hex_59.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortPlaceB
import Definitions.hex_48.hex_40.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SumHvPrimaryKernel
import Theorems.hex_5d.hex_b1.Thm_GlobalTheory_CoreTrace_Rel_trans
import Theorems.hex_54.hex_af.Thm_GlobalTheory_CoreTrace_Rel_symm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_d5.hex_c1.Thm_GlobalTheory_PlaceInt_moves_mul
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_1b.hex_38.Thm_GlobalTheory_SymLiftMul_prod_pow
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_bb.hex_49.Thm_GlobalTheory_UnivPol_isLocallyNoetherian
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_d2.hex_cb.Thm_P2M_GlobalTheory_SecTie_Comparison__symm_78cd997e8c91
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
set_option autoImplicit false
open GlobalTheory GlobalTheory.CoreTrace
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {T : CDVR} {x : Sp T.Fr ⟶ Xo.X} {n k : ℕ}
namespace GlobalTheory.CoreTrace
theorem _root_.solution (hk : Odd k) (u u' : Fin n → (ptO Xo x ⟶ Xo.univ.t.G)) (hu : ∀ b, u b ^ k = 1)
    (hu' : ∀ b, u' b ^ k = 1)
    (hiso : ∀ ε : Fin n → Γ((ptO Xo x).left, ⊤)ˣ,
      (∀ b, WeilIs Xo.univ.t.G Xo.univ.t.PP.L (k : ℤ) (u b) (u' b) (ε b)) → ∏ b, ε b = 1)
    {F F₁ F₂ F₃ : Fin n → SecN Xo x k} (h₁ : ∀ b, Moves Xo (u' b) (F b) (F₁ b))
    (h₂ : ∀ b, Moves Xo (u b) (F₁ b) (F₂ b)) (h₃ : ∀ b, Moves Xo (u b * u' b) (F b) (F₃ b)) : Rel F₃ F₂ := by
  have hLaw : Laws := GlobalTheory.firstFiveLaws.1
  have := UnivPol.isLocallyNoetherian Xo
  have hw : ∀ b, ∃ ε : Γ((ptO Xo x).left, ⊤)ˣ, WeilIs Xo.univ.t.G Xo.univ.t.PP.L (k : ℤ) (u b) (u' b) ε :=
    fun b => ((hLaw.weil Xo.X (UnivPol.pol Xo) k (ptO Xo x)).1 (u b) (u' b) (hu b) (hu' b)).exists
  choose ε hε using hw
  choose r hr hrk hF using fun b => moves_mul E H Dw l Xo T.Fr x k hk (u b) (u' b) (ε b) (hu b) (hu' b) (hε b)
  have hint : ∀ b, ∃ v : T.V, algebraMap T.V T.Fr v = r b := fun b =>
    IsIntegrallyClosed.algebraMap_eq_of_integral (IsIntegral.of_pow hk.pos (by rw [hrk]; exact isIntegral_one))
  choose v hv using hint
  have inj := IsFractionRing.injective T.V T.Fr
  have bij : Function.Bijective (toΓ T.Fr) :=
    ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of T.Fr)).inv
  have h2 : (∏ b, r b) ^ 2 = 1 := by
    apply bij.1
    rw [map_pow, map_prod, ← Finset.prod_pow, map_one, Finset.prod_congr rfl fun b _ => hr b]
    exact (Units.coe_prod ε Finset.univ).symm.trans (congrArg Units.val (hiso ε hε))
  have hk' : (∏ b, r b) ^ k = 1 := by rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun b _ => hrk b
  refine ⟨v, inj ?_, fun b => inj (by rw [map_pow, hv, hrk, map_one]), fun b j => ?_⟩
  · obtain ⟨t, rfl⟩ := hk
    rw [pow_succ, pow_mul, h2, one_pow, _root_.one_mul] at hk'
    rw [map_prod, map_one, ← hk']
    exact Finset.prod_congr rfl fun b _ => hv b
  · rw [hv]
    exact hF b _ _ _ _ (h₁ b) (h₂ b) (h₃ b) j
end GlobalTheory.CoreTrace
