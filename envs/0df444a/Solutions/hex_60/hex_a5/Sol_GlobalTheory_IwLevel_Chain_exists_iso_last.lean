-- Prove2me | solution 1 for GlobalTheory.IwLevel.Chain.exists_iso_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:58:09.78851+00:00
-- url     : https://prove2.me/submissions/89804003-fb91-4430-955d-2ae5960d1e2c

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_d0.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ConstPullback
import Definitions.hex_4e.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDefiniteDatumGoodObj
import Definitions.hex_ff.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MulAFiniteFlatSurjectiveEtale
import Definitions.hex_1d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_QuotientIsAbelianSchemeOfQuotientScheme
import Definitions.hex_5f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqMulOfRankAtStalk
import Definitions.hex_e9.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CompEqOneIffPush
import Theorems.hex_c1.hex_cb.Thm_GlobalTheory_IwLevel_IsIsogDeg_epi
import Theorems.hex_93.hex_7c.Thm_P2M_GlobalTheory_IwLevel_Chain___lin_be960f735599
import Theorems.hex_6f.hex_44.Thm_GlobalTheory_IwLevel_Chain_existsUnique_close
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_af.hex_e8.Thm_GlobalTheory_AbelianQuotient_exists_desc
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_85.hex_e5.Thm_GlobalTheory_FlatQuotient_exists_desc
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_e8.hex_d2.Thm_GlobalTheory_UU_TQ_exists_desc
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm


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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (RingAct)
open scoped CategoryTheory.Obj NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.IwLevel
variable {S S' : Scheme.{0}} {O : Type} [Ring O]
variable {A : Over S} [GrpObj A] [IsCommMonObj A]
attribute [instance] Chain.grp Chain.comm
open GlobalTheory.IwLevel.Chain
variable {ρ : RingAct A O} {𝔴 : Ideal O} {d n : ℕ} (C : Chain ρ 𝔴 d n)
namespace GlobalTheory.IwLevel.Chain
theorem _root_.solution {ϖ : O} (h𝔴 : 𝔴 = Ideal.span {ϖ}) {e : ℕ} (hϖ : IsIsogDeg (ρ.act ϖ) e) :
    ∃ g : C.B (Fin.last n) ≅ A, C.π (Fin.last n) ≫ g.hom = ρ.act ϖ := by
  obtain ⟨g, hg, -⟩ := C.existsUnique_close (Fin.last n) (a := ϖ) (h𝔴 ▸ Ideal.subset_span rfl)
  have := hϖ.fin; have := hϖ.flat; have := hϖ.surj; have := hϖ.epi
  have := (C.π_deg (Fin.last n)).epi
  have := (C.π_lin (Fin.last n)).hom
  have := ρ.hom ϖ
  obtain ⟨g', hg'⟩ := AbelianQuotient.exists_desc (ρ.act ϖ) (C.π (Fin.last n)) fun W x y e => by
    have h1 : (x / y) ≫ ρ.act ϖ = 1 := by rw [GrpObj.div_comp, e, div_self']
    have h2 := (C.ker_last W _).2 (h𝔴 ▸ (killedBy_span ρ {ϖ} _).2 fun a ha => by rw [ha]; exact h1)
    rwa [GrpObj.div_comp, div_eq_one] at h2
  exact ⟨⟨g, g', by rw [← cancel_epi (C.π (Fin.last n)), ← Category.assoc, hg, hg', Category.comp_id],
    by rw [← cancel_epi (ρ.act ϖ), ← Category.assoc, hg', hg, Category.comp_id]⟩, hg⟩
end GlobalTheory.IwLevel.Chain
