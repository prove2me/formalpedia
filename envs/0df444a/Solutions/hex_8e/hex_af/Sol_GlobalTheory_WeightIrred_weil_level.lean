-- Prove2me | solution 1 for GlobalTheory.WeightIrred.weil_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:23:41.889156+00:00
-- url     : https://prove2.me/submissions/cbd8718f-5ed8-47f3-9756-7c57e0160954

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_bc.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsOperators
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AddHomExtSingle
import Definitions.hex_d9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGlobalGenerators
import Definitions.hex_17.hex_59.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LinearIndependentOfCommSmul
import Definitions.hex_7e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightSpaceIrreducibleResidue
import Theorems.hex_ae.hex_84.Thm_GlobalTheory_WeightIrred_pt_pow
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_73.hex_70.Thm_GlobalTheory_ThetaReal_eStd_nsmul
import Theorems.hex_8f.hex_fc.Thm_GlobalTheory_ThetaReal_nsmul_self
import Theorems.hex_85.hex_e8.Thm_GlobalTheory_ThetaReal_pt_nsmul
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.WeightIrred
open ThetaReal GlobalGen
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
namespace GlobalTheory.WeightIrred
theorem _root_.solution (hL : Laws) [hA : ArithBase o Ω] (ρ : S.Real) (a b : S.Gam) (c : (S.R)ˣ)
    (hc : (c : S.R) = algebraMap o S.R (S.ζ ^ (S.r * S.N * (S.r • eStd S.g _ a b).val))) :
    WeilIs ρ.P.A ρ.P.L S.N (ρ.pt (S.r • a)) (ρ.pt (S.r • b)) (unitOn c) := by
  have := hA.ded
  have : Algebra.FiniteType o S.R := (Subalgebra.fg_iff_finiteType _).1 S.fg
  have : IsNoetherianRing S.R := Algebra.FiniteType.isNoetherianRing o S.R
  have : IsLocallyNoetherian (Sp S.R) := inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of S.R)))
  let φ : o →+* Γ((baseOver (Sp S.R)).left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of S.R)).inv.hom.comp (algebraMap o S.R)
  obtain ⟨h0, hsm⟩ := pt_nsmul ρ.pt ρ.pt_add
  have h₁ := ρ.weil a (S.r • b) c (by rw [eStd_nsmul, hc])
  have h₂ := (hL.weil _ ρ.P S.N (baseOver (Sp S.R))).2.2.2 S.r (ρ.pt a) (ρ.pt (S.r • b)) (unitOn c)
    (by rw [mul_comm, ← map_natCast φ]; exact S.unit.map φ)
    (by rw [← hsm, mul_comm S.N S.r, nsmul_self, h0]) (pt_pow ρ b)
  rw [hsm S.r a]
  refine h₂.1 ?_
  rw [← Nat.cast_mul, mul_comm S.N S.r]
  exact h₁
end GlobalTheory.WeightIrred
