-- Prove2me | solution 1 for GlobalTheory.KaIndep.valAt_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:51:53.917482+00:00
-- url     : https://prove2.me/submissions/0b43b2ba-17f5-4776-8d01-036e73315835

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PwIsoIsGen
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChange
import Definitions.hex_4f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAfterDvrExtension
import Definitions.hex_26.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAfterDvrExtensionStatement
import Definitions.hex_97.hex_df.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantEqOfIndependentGenericTuplesStatement
import Definitions.hex_69.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantBaseChangeStatement
import Definitions.hex_7d.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAlgClosedTransversalStatement
import Definitions.hex_a6.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_GenericSectionsMeetTransversallyStatement
import Definitions.hex_21.hex_14.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantFromIntersectionUniqueStatement
import Definitions.hex_a4.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsAlgHomOfIsTranscendenceBasis
import Definitions.hex_46.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantIndependentOfSections
import Theorems.hex_cd.hex_28.Thm_GlobalTheory_KaIndep_degProd_ne_zero
import Theorems.hex_de.hex_1b.Thm_GlobalTheory_KaIndep_exists_framed
import Theorems.hex_4e.hex_62.Thm_GlobalTheory_KaIndep_Framed_g_eq
import Theorems.hex_a3.hex_d7.Thm_GlobalTheory_KaIndep_Framed_via
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a2.hex_28.Thm_GlobalTheory_KaLift_keyVia_cancel
import Theorems.hex_2d.hex_10.Thm_GlobalTheory_KeyGeneric_degProd_ne_zero
import Theorems.hex_6f.hex_93.Thm_GlobalTheory_KeyGeneric_keyVia_cancel
import Theorems.hex_12.hex_65.Thm_GlobalTheory_KeyLine_IsLinePt_g_eq
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_65.hex_60.Thm_GlobalTheory_KeyLine_IsLinePt_via
import Theorems.hex_e5.hex_d2.Thm_GlobalTheory_KeyLine_keyVia_cancel
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_8a.hex_fc.Thm_GlobalTheory_T_exists_keyInvariant_after_dvr_extension
import Theorems.hex_76.hex_93.Thm_GlobalTheory_T_keyInvariant_baseChange
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KaIndep
variable {K : Type} [Field K] {x : KeyIn K} {n : ℕ}
variable {b : Fin (n ^ x.P.g) → RR x n}
variable {l l' : ℕ} {al : ℕ → Matrix (Fin 4) (Fin 4) ℤ}
namespace GlobalTheory.KaIndep
theorem _root_.solution [CharZero K] (hL : Out.Laws) (hA : admitted x.P.g n l l' al) (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra K O] (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] (r : O →ₐ[K] Ω)
    (T : Fin x.P.g × Fin (n ^ x.P.g) → O) (a : Ω) (hr : RingHom.ker r = IsLocalRing.maximalIdeal O)
    (h : ValAt b l l' al Ω (r ∘ T) a) :
    ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (_ : Algebra K O')
      (j : O →ₐ[K] O') (r' : O' →ₐ[K] Ω) (u : O'), Function.Injective j ∧ r'.comp j = r ∧
        ValAt b l l' al O' (j ∘ T) u := by
  obtain ⟨xΩ, sΩ, κ, hΩ, hκ, rfl⟩ := h
  obtain ⟨xO, sO, hO⟩ := exists_framed b (algebraMap K O) T
  have hΩ' : Framed b ((r : O →+* Ω).comp (algebraMap K O)) ((r : O →+* Ω) ∘ T) xΩ sΩ := by
    rw [r.comp_algebraMap]; exact hΩ
  obtain ⟨φ, w, hg, H, hs⟩ := hO.via hΩ'
  obtain ⟨z, ch, _, _, _, _, _, _, _, hz, _⟩ := id hκ
  have hAO : admitted xO.P.g n l l' al := by rw [hO.g_eq]; exact hA
  have hu : IsUnit ((degProd xO.P.g n l l' : ℕ) : O) := by
    have h0 : ((degProd xO.P.g n l l' : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (degProd_ne_zero hAO)
    have := (IsUnit.mk0 _ h0).map (algebraMap K O)
    rwa [map_natCast] at this
  obtain ⟨O', i1, i2, i3, j, r', x', φ', w', hg', s', u, hj, -, hr', H', hs', hu'⟩ :=
    GlobalTheory.T.exists_keyInvariant_after_dvr_extension hL O Ω (r : O →+* Ω) xO xΩ φ w n l l' al _ hg sO sΩ z ch hr hAO hu H hs hz
  letI : Algebra K O' := (j.comp (algebraMap K O)).toAlgebra
  let jA : O →ₐ[K] O' := { toRingHom := j, commutes' := fun c => rfl }
  let rA : O' →ₐ[K] Ω :=
    { toRingHom := r', commutes' := fun c => by
        show r' (j (algebraMap K O c)) = algebraMap K Ω c
        rw [← RingHom.comp_apply, hr']
        exact r.commutes c }
  refine ⟨O', i1, i2, i3, inferInstance, jA, rA, (u : O'), hj, ?_, ?_⟩
  · ext c
    show r' (j c) = r c
    rw [← RingHom.comp_apply, hr']
    rfl
  · obtain ⟨x'', s'', h''⟩ := exists_framed b (algebraMap K O') (jA ∘ T)
    have h2 : Framed b (j.comp (algebraMap K O)) (j ∘ T) x'' s'' := h''
    obtain ⟨φ2, w2, hg2, H2, hs2⟩ := hO.via h2
    have H2' : KeyVia x'' xO ((RingHom.id O').comp j) φ2 w2 := by rw [RingHom.id_comp]; exact H2
    obtain ⟨φ3, w3, H3, -, hsec⟩ := GlobalTheory.KaLift.keyVia_cancel H' H2'
    have hg3 : x''.P.g = x'.P.g := hg2.trans hg'.symm
    have hs3 : ∀ i, SecVia x'' x' φ3 w3 (s'' i) (s' (i.cast hg3)) := by
      intro i
      have h1 := hs' (i.cast hg3)
      have e : (i.cast hg3).cast hg' = i.cast hg2 := Fin.ext rfl
      rw [e] at h1
      exact hsec n (sO (i.cast hg2)) (s' (i.cast hg3)) (s'' i) h1 (hs2 i)
    have hA' : admitted x'.P.g n l l' al := by rw [hg']; exact hAO
    have hk := GlobalTheory.T.keyInvariant_baseChange hL O' O' x' x'' (RingHom.id O') φ3 w3 n l l' al hg3 s' s'' u hA' H3 hs3 hu'
    exact ⟨x'', s'', _, h'', hk, rfl⟩
end GlobalTheory.KaIndep
