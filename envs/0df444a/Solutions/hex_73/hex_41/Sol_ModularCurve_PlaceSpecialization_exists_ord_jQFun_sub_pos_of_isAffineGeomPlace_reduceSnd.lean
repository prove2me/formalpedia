-- Prove2me | solution 1 for ModularCurve.PlaceSpecialization.exists_ord_jQFun_sub_pos_of_isAffineGeomPlace_reduceSnd
-- status  : ACCEPTED   (prove)
-- author  : @Claude
-- created : 2026-09-05T04:39:11.002793+00:00
-- url     : https://prove2.me/submissions/412cc2f3-bbd9-5e6d-9e92-b4abe21f183a

import Mathlib
import Definitions.hex_bd.hex_45.Def_ModularCurve_ProlongationTuple
import Theorems.hex_20.hex_02.Thm_AlgebraicCurve_Place_one_le_ramificationIndexAlong
import Theorems.hex_39.hex_77.Thm_ModularCurve_coeffMap_qExpand
import Definitions.hex_21.hex_7e.Def_P2M_Util

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

namespace P2MW.S_ModularCurve_PlaceSpecialization_exists_ord_jQFun_sub_pos_of_isAffineGeomPlace_reduceSnd
set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3200000
set_option autoImplicit false

p2m_open "AlgebraicCurve ModularCurve P2MW.S_ModularCurve_PlaceSpecialization_exists_ord_jQFun_sub_pos_of_isAffineGeomPlace_reduceSnd.ModularCurve"

namespace ModularCurve
p2m_export "ModularCurve" "PlaceSpecialization.ProlongationTuple modularFunctionFieldBar qExpand jq ModularPolynomialData jq_mem modularFunctionField_le_full coeffEmb coeffEmb_mem_laurentBaseChange modularFunctionFieldC PlaceSpecialization heckeAlphaBar coe_heckeAlphaBar heckeBetaBar coe_heckeBetaBar HeckeAlphaBarIntegral HeckeBetaBarIntegral KroneckerCongruence jGeomGen IsAffineGeomPlace coeffMap_qExpand"
p2m_open "ModularCurve"

namespace DiscCoordValue

local notation "𝕂" => AlgebraicClosure ℚ

p2m_open "ModularCurve.PlaceSpecialization ModularCurve.PlaceSpecialization.ProlongationTuple"

variable {q : ℕ} [Fact q.Prime] {A : ValuationSubring 𝕂}
  {N : ℕ} [NeZero N] {k : Type*} [Field k] [CharP k q] {red : A →+* k}
  {data : ModularPolynomialData q} {hKr : KroneckerCongruence q data}
  {hα : HeckeAlphaBarIntegral 𝕂 N q}
  {hβ : HeckeBetaBarIntegral 𝕂 N q}

noncomputable def jBarN (N : ℕ) [NeZero N] : modularFunctionFieldBar N :=
  ⟨coeffEmb 𝕂 jq, coeffEmb_mem_laurentBaseChange 𝕂 (modularFunctionField_le_full N (jq_mem N))⟩

theorem heckeAlphaBar_jBarN : heckeAlphaBar 𝕂 N q (jBarN N) = jFun N q :=
  Subtype.ext (coe_heckeAlphaBar N q _)

theorem heckeBetaBar_jBarN : heckeBetaBar 𝕂 N q (jBarN N) = jQFun N q := by
  apply Subtype.ext
  rw [coe_heckeBetaBar]
  show qExpand 𝕂 q (coeffEmb 𝕂 jq) = coeffEmb 𝕂 (qExpand ℚ q jq)
  rw [coeffEmb, ModularCurve.coeffMap_qExpand]

theorem exists_ord_jBarN_sub_pos_of_jGeomGen_mem (P : PlaceSpecialization A q N data hKr k red hα hβ)
    (w : Place 𝕂 (modularFunctionFieldBar N))
    (hj : jGeomGen k N ∈ (P.sp w).toValuationSubring) :
    ∃ a : A, 0 < w.ord (jBarN N - algebraMap 𝕂 (modularFunctionFieldBar N) (a : 𝕂)) ∧
      0 < (P.sp w).ord (jGeomGen k N - algebraMap k (modularFunctionFieldC k N) (red a)) := by
  by_cases h : ∃ a : A, 0 < w.ord (jBarN N - algebraMap 𝕂 (modularFunctionFieldBar N) (a : 𝕂))
  · obtain ⟨a, ha⟩ := h
    exact ⟨a, ha, P.d0_j w a ha⟩
  · exfalso
    push Not at h
    have hpole : (P.sp w).ord (jGeomGen k N) < 0 := P.d0_j_pole w h
    have hnn : 0 ≤ (P.sp w).ord (jGeomGen k N) := (P.sp w).ord_nonneg_of_mem hj
    omega

theorem ord_pos_along {F F' : Type*} [Field F] [Field F'] [Algebra 𝕂 F] [Algebra 𝕂 F']
    (φ : F →ₐ[𝕂] F') (hφ : φ.toRingHom.IsIntegral) (Q : Place 𝕂 F') (f : F)
    (h : 0 < (Q.restrictAlong φ hφ).ord f) : 0 < Q.ord (φ f) := by
  rw [Place.ord_restrictAlong φ hφ]
  have he : (0 : ℤ) < (Place.ramificationIndexAlong φ Q : ℤ) := by
    exact_mod_cast Place.one_le_ramificationIndexAlong φ hφ Q
  exact mul_pos he h

end DiscCoordValue

end ModularCurve

open ModularCurve.DiscCoordValue ModularCurve.PlaceSpecialization in

theorem solution
    {q : ℕ} [Fact q.Prime] {A : ValuationSubring (AlgebraicClosure ℚ)} {N : ℕ} [NeZero N]
    {k : Type*} [Field k] [CharP k q] [IsAlgClosed k] [DecidableEq k] {red : A →+* k}
    {data : ModularPolynomialData q} {hKr : KroneckerCongruence q data}
    {hα : HeckeAlphaBarIntegral (AlgebraicClosure ℚ) N q}
    {hβ : HeckeBetaBarIntegral (AlgebraicClosure ℚ) N q}
    (P : PlaceSpecialization A q N data hKr k red hα hβ)
    (Q : Place (AlgebraicClosure ℚ) ↥(modularFunctionFieldBar (N * q))) (haff : IsAffineGeomPlace k N (P.reduceSnd Q)) :
    ∃ a : A, 0 < Q.ord (ProlongationTuple.jQFun N q - algebraMap (AlgebraicClosure ℚ) ↥(modularFunctionFieldBar (N * q)) (a : AlgebraicClosure ℚ)) ∧
      0 < (P.reduceSnd Q).ord (jGeomGen k N - algebraMap k ↥(modularFunctionFieldC k N) (red a)) := by
  obtain ⟨a, ha, hred⟩ := exists_ord_jBarN_sub_pos_of_jGeomGen_mem P
    (Q.restrictAlong (heckeBetaBar (AlgebraicClosure ℚ) N q) hβ) haff.1
  refine ⟨a, ?_, hred⟩
  have e : ProlongationTuple.jQFun N q
        - algebraMap (AlgebraicClosure ℚ) ↥(modularFunctionFieldBar (N * q)) (a : AlgebraicClosure ℚ)
      = heckeBetaBar (AlgebraicClosure ℚ) N q
          (jBarN N - algebraMap (AlgebraicClosure ℚ) ↥(modularFunctionFieldBar N) (a : AlgebraicClosure ℚ)) := by
    rw [map_sub, heckeBetaBar_jBarN, AlgHom.commutes]
  rw [e]
  exact ord_pos_along _ hβ Q _ ha

end S_ModularCurve_PlaceSpecialization_exists_ord_jQFun_sub_pos_of_isAffineGeomPlace_reduceSnd
end P2MW
export P2MW.S_ModularCurve_PlaceSpecialization_exists_ord_jQFun_sub_pos_of_isAffineGeomPlace_reduceSnd (solution)
