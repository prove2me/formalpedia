-- Prove2me | solution 1 for GlobalTheory.PinsOverField.exists_half_tupPrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:14:27.044524+00:00
-- url     : https://prove2.me/submissions/7bb86619-8063-42b5-912a-ba6a76e0bc0e

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_3a.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapEq
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_39.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_TupPrimeEmpty
import Definitions.hex_b2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOmegaField
import Definitions.hex_5e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNumberFieldHeckeCharacterSqrtNormValues
import Definitions.hex_7d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PbEqOfTie
import Definitions.hex_ef.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocKIntMem
import Definitions.hex_42.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoversAtOverField
import Definitions.hex_9a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNormalisedTupleDataOverCoefficientField
import Theorems.hex_24.hex_92.Thm_GlobalTheory_PinsOverField_coverHalf_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_6e.hex_96.Thm_Formalism_HC_Der_two_dvd_QS
import Theorems.hex_b1.hex_c6.Thm_Formalism_HC_HostRaw_two_dvd_QS
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_04.hex_5a.Thm_GlobalTheory_CoverHalf_exists_half_of_laws
import Theorems.hex_4e.hex_31.Thm_GlobalTheory_FrameReadHw_PM_prod
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PinsOverField
open GlobalTheory.CoverHalf GlobalTheory.TwistField GlobalTheory.PinnedData
open scoped nonZeroDivisors
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.PinsOverField
theorem _root_.solution (T : Core D) (R : RealDat D A Ks) {μ0 : T0} (hT : LawsM T) (hL : R.toLevCh.Is μ0)
    (hO : T.pb = R.C.P.pb) (hG : QGuard R) (t : T0) :
    ∃ l₂ : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level T.Q.H, IsCoverLevel T.Q.l (tupPrime R t) (coverHalf D (R.Q t)) l₂ ∧
      HalfIs R t T.Q.l.Mb (coverHalf D (R.Q t)) := by
  obtain ⟨pd, l₂, h1, h2⟩ := exists_half_of_laws T R hT hL hO hG t
  have hb : (T.Q.H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) = bH D :=
    RingHom.ext fun a => RingOfIntegers.ext (T.Q.H.bar_eq a)
  have h3 : ∀ PP ∈ R.Q t, (2 : 𝓞 D.host.E) ∉ PP.asIdeal := fun PP hPP h => hG.2 t PP hPP (by
    rw [Nat.cast_mul, Nat.cast_mul, mul_assoc]
    obtain ⟨c, hc⟩ := D.host.two_dvd_QS
    refine Ideal.mul_mem_right _ _ ?_
    rw [hc, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (by exact_mod_cast h))
  have h4 := coverHalf_mul (hL.Q_pl t) h3 (hG.1 t)
  have h5 := l₂.prod
  rw [h1.2.2.2.1, Ideal.map_mul, mul_mul_mul_comm, T.Q.l.prod, hb, h4, h1.2.1, Ideal.span_singleton_mul_span_singleton,
    ← Nat.cast_mul] at h5
  have h6 := congrArg Ideal.absNorm h5
  rw [Ideal.absNorm_span_natCast, Ideal.absNorm_span_natCast] at h6
  have h7 := Nat.pow_left_injective Module.finrank_pos.ne' h6
  have h8 : tupPrime R t = pd := Nat.eq_of_mul_eq_mul_left (by have := T.Q.l.three_le; omega) h7
  exact ⟨l₂, h8 ▸ h1, h2⟩
end GlobalTheory.PinsOverField
