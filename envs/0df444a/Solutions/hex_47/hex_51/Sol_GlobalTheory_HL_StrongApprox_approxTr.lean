-- Prove2me | solution 1 for GlobalTheory.HL.StrongApprox.approxTr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T08:35:28.34664+00:00
-- url     : https://prove2.me/submissions/8bed6de3-bf68-43c1-9bdb-443d5d9fe592

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GFrames
import Definitions.hex_32.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsIntegralOfQuad
import Definitions.hex_e4.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationAdditiveQuadraticExtension
import Theorems.hex_28.hex_7f.Thm_GlobalTheory_HL_StrongApprox_approxF
import Theorems.hex_43.hex_d7.Thm_GlobalTheory_HL_StrongApprox_exists_place
import Theorems.hex_1b.hex_d3.Thm_GlobalTheory_HL_StrongApprox_exists_d
import Theorems.hex_27.hex_ea.Thm_GlobalTheory_HL_StrongApprox_O_of_int
import Theorems.hex_f5.hex_e6.Thm_GlobalTheory_HL_StrongApprox_decomp
import Theorems.hex_b1.hex_06.Thm_GlobalTheory_HL_StrongApprox_fin_two
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_HL_PlacesInt_integers_local
import Theorems.hex_95.hex_3a.Thm_GlobalTheory_HL_PlacesInt_nontrivial_Ep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL NumberField IsDedekindDomain
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.StrongApprox
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E}
namespace GlobalTheory.HL.StrongApprox
theorem _root_.solution (A : Places F E sig) (c : ∀ p, ((A.loc p).Fp)ˣ)
    (hc : {p | ¬ ∃ u : (𝒪[(A.loc p).Fp])ˣ, ((u : 𝒪[(A.loc p).Fp]) : (A.loc p).Fp) = c p}.Finite)
    (t : E) (y : ∀ p, (A.loc p).Ep) (hy : {p | y p ∉ (A.L p).O}.Finite)
    (hyt : ∀ p, y p + (A.L p).cj (y p) = (A.loc p).ιE t) :
    ∃ x : E, x + sig x = t ∧ ∀ p, ∃ o ∈ (A.L p).O,
      (A.loc p).ιE x - y p = algebraMap (A.loc p).Fp (A.loc p).Ep (c p) * o := by
  obtain ⟨d, hd, hd0⟩ := exists_d A
  have hdO : ∀ p, (A.loc p).ιE (d : E) ∈ (A.L p).O := (PlacesInt.integers_local A).1 _ |>.2 ⟨d, rfl⟩
  have hdi := (PlacesInt.integers_local A).2.1 (d : E)⁻¹
  have ht : sig t = t := by
    obtain ⟨p⟩ := exists_place F
    haveI := PlacesInt.nontrivial_Ep (A.loc p)
    apply (A.loc p).ιE.injective
    rw [← (A.loc p).cj_ιE, ← A.L_cj, ← hyt p, map_add, (A.L p).cj_cj, add_comm]
  choose a b hab hA hint using fun p => decomp A d hd hd0 p (y p)
  have hbad : ∀ p, p ∉ {p | y p ∉ (A.L p).O} ∪ {p | (A.loc p).ιE (d : E)⁻¹ ∉ (A.L p).O} ∪
      {p : HeightOneSpectrum (𝓞 F) | (A.loc p).ιF 2⁻¹ ∉ 𝒪[(A.loc p).Fp]} →
      a p ∈ 𝒪[(A.loc p).Fp] ∧ b p ∈ 𝒪[(A.loc p).Fp] := by
    intro p hp
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hp
    exact hint p hp.1.1 hp.1.2 hp.2
  have hfin := (hy.union hdi).union (fin_two A)
  obtain ⟨β, hβ⟩ := approxF A c hc b (hfin.subset fun p hp => by_contra fun h => hp (hbad p h).2)
  refine ⟨algebraMap F E 2⁻¹ * t + algebraMap F E β * d, ?_, fun p => ?_⟩
  · rw [map_add, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, ht, hd, map_inv₀, map_ofNat]
    field_simp
    ring
  obtain ⟨o2, ho2⟩ := hβ p
  refine ⟨algebraMap _ _ (o2 : (A.loc p).Fp) * (A.loc p).ιE d, mul_mem (O_of_int A p o2) (hdO p), ?_⟩
  have e2 := congrArg (algebraMap (A.loc p).Fp (A.loc p).Ep) ho2
  rw [map_sub, map_mul] at e2
  rw [map_add, map_mul, map_mul, (A.loc p).compat β]
  linear_combination (A.loc p).ιE d * e2 - hab p - hA p - (A.loc p).ιE (algebraMap F E 2⁻¹) * hyt p
end GlobalTheory.HL.StrongApprox
