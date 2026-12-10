-- Prove2me | solution 1 for Formalism.L2.Col.mhl_isHeckeNbr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T04:47:03.971064+00:00
-- url     : https://prove2.me/submissions/4e623689-88b7-4d33-a315-4f04b4be65d2

import Mathlib
import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
import Definitions.hex_32.hex_37.Def_Formalism_LocalToGlobal_Columns_MtHeckeLoc
import Theorems.hex_1d.hex_02.Thm_Formalism_L2_Col_conjPrime_conjPrime
import Theorems.hex_eb.hex_c6.Thm_Formalism_L2_Col_mhl_locP_Pb
import Theorems.hex_3a.hex_0a.Thm_Formalism_L2_Col_mem_localization_globalLattice_mul_of_mem
import Theorems.hex_d9.hex_03.Thm_Formalism_L2_Col_mhl_smul_locP_P
import Theorems.hex_34.hex_d9.Thm_Formalism_L2_Col_localization_globalLattice_mul_of_not_isOver
import Theorems.hex_33.hex_40.Thm_Formalism_L2_Col_mhlPhi_surj
import Theorems.hex_b7.hex_ed.Thm_Formalism_L2_Col_isHeckeNbr_iff
import Theorems.hex_41.hex_ab.Thm_Formalism_L2_DIV_lc_iInf_locP
import Theorems.hex_98.hex_79.Thm_Formalism_L2_DIV_lc_le_of_le_locP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) {n : ℕ} [NeZero n] {v : HeightOneSpectrum (𝓞 F)} {Pb : Pl E} (U : MhlUnif Pb) (k : ℕ)
namespace Formalism.L2.Col
theorem _root_.solution (hov : IsOver v Pb) (hov2 : ∀ Q : Pl E, IsOver v Q → Q = Pb ∨ Q = conjPrime₂ Pb) (hk : k ≤ n)
    (x : UAd hc n) :
    IsHeckeNbr (conjPrime₂ Pb).asIdeal k (Formalism.UG.CS.globLat (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (stdLat E n))
      (Formalism.UG.CS.globLat ((x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) * ((mhlEta hc n v U.hπ0 k : UAd hc n) :
        GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))) (stdLat E n)) := by
  set X : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F) := (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) with hX
  set η : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F) := ((mhlEta hc n v U.hπ0 k : UAd hc n) :
    GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) with hη
  set N := Formalism.UG.CS.globLat X (stdLat E n) with hN
  set N' := Formalism.UG.CS.globLat (X * η) (stdLat E n) with hN'
  rw [isHeckeNbr_iff, conjPrime_conjPrime]
  refine ⟨?_, ?_, ?_⟩
  · refine Formalism.L2.DIV.lc_le_of_le_locP fun Q => ?_
    rw [Submodule.smul_le]
    intro p hp z hz
    by_cases hQ : IsOver v Q
    · rcases hov2 Q hQ with rfl | rfl
      · exact Submodule.smul_mem _ p ((mhl_locP_Pb hc U k hov X z).1 (le_locP _ _ hz)).1
      · exact mhl_smul_locP_P hc U k hov X (le_locP _ _ hz) hp
    · rw [← localization_globalLattice_mul_of_not_isOver hc U k X hQ]
      exact Submodule.smul_mem _ p (le_locP _ _ hz)
  · refine Formalism.L2.DIV.lc_le_of_le_locP fun Q => ?_
    rw [Submodule.smul_le]
    intro p hp z hz
    by_cases hQ : IsOver v Q
    · rcases hov2 Q hQ with rfl | rfl
      · refine (mhl_locP_Pb hc U k hov X (p • z)).2 ⟨Submodule.smul_mem _ p (le_locP _ _ hz), fun i _ => ?_⟩
        rw [pullV_osmul, mhl_redA_unit p (mhl_intAt_of_int ((mem_globLat X z).1 hz i)),
          Ideal.Quotient.eq_zero_iff_mem.2 hp, zero_mul]
      · exact mem_localization_globalLattice_mul_of_mem hc U k hov X (Submodule.smul_mem _ p (le_locP _ _ hz))
    · rw [localization_globalLattice_mul_of_not_isOver hc U k X hQ]
      exact Submodule.smul_mem _ p (le_locP _ _ hz)
  · have hker : LinearMap.ker (mhlPhi X Pb hk) = (N' ⊓ N).comap N.subtype := by
      ext ⟨z, hz⟩
      rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_inf]
      constructor
      · intro h0
        refine ⟨?_, hz⟩
        rw [← Formalism.L2.DIV.lc_iInf_locP N', Submodule.mem_iInf]
        intro Q
        by_cases hQ : IsOver v Q
        · rcases hov2 Q hQ with rfl | rfl
          · refine (mhl_locP_Pb hc U k hov X z).2 ⟨le_locP _ _ hz, fun i hi => ?_⟩
            exact congrFun h0 ⟨i.1, hi⟩
          · exact mem_localization_globalLattice_mul_of_mem hc U k hov X (le_locP _ _ hz)
        · rw [localization_globalLattice_mul_of_not_isOver hc U k X hQ]
          exact le_locP _ _ hz
      · rintro ⟨h1, -⟩
        funext i
        exact ((mhl_locP_Pb hc U k hov X z).1 (le_locP _ _ h1)).2 ⟨i.1, lt_of_lt_of_le i.2 hk⟩ i.2
    exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans
      ((mhlPhi X Pb hk).quotKerEquivOfSurjective (mhlPhi_surj hc x Pb hk))⟩
end Formalism.L2.Col
