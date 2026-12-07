-- Prove2me | solution 1 for GroundTheory.Global.Quadratic.dvd_level_of_dvd_discr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:39:16.454787+00:00
-- url     : https://prove2.me/submissions/8e5197f3-9b32-4fdb-a4fd-572934a97aeb

import Mathlib
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
import Theorems.hex_d7.hex_fe.Thm_GroundTheory_Global_Quadratic_galChar_conj
import Theorems.hex_cf.hex_f0.Thm_GroundTheory_Global_Quadratic_conj_mem_inertia_of_dvd
import Theorems.hex_28.hex_12.Thm_GroundTheory_Global_Quadratic_units_neg_one_ne_one
import Theorems.hex_29.hex_d7.Thm_GroundTheory_Global_Quadratic_heckeCharacterOfChar_galChar
import Theorems.hex_56.hex_3d.Thm_GroundTheory_Global_DirichletHecke_dvd_conductor_iff
import Theorems.hex_c3.hex_69.Thm_GroundTheory_Global_IdeleGroup_dvd_conductor_iff
import Theorems.hex_86.hex_1e.Thm_GroundTheory_Global_Quadratic_isPrimitive_kronecker
import Theorems.hex_77.hex_85.Thm_GroundTheory_Global_not_dvd_conductor_heckeCharacterOfChar_iff
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Module
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
open RationalSymbol
variable (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]
namespace GroundTheory.Global.Quadratic
theorem _root_.solution (h : (prime v : ℤ) ∣ discr K) : prime v ∣ level K := by
  have w := placeAbove (L := K) v
  have hnot : ¬ ∀ σ ∈ (placeAbove (L := K) v).asIdeal.inertia Gal(K/ℚ), galChar K σ = 1 :=
    fun hall ↦ units_neg_one_ne_one
      ((galChar_conj K).symm.trans (hall _ (conj_mem_inertia_of_dvd K v _ h)))
  have hdvd : v.asIdeal ∣ (heckeCharacterOfChar (galChar K)).conductor := by
    by_contra hn
    exact hnot ((not_dvd_conductor_heckeCharacterOfChar_iff _ v _).1 hn)
  rw [heckeCharacterOfChar_galChar] at hdvd
  exact (DirichletHecke.dvd_conductor_iff _ (isPrimitive_kronecker K) v).1 hdvd
end GroundTheory.Global.Quadratic
