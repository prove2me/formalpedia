-- Prove2me | solution 1 for GlobalTheory.ZH.GlobalGen.sum_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:57:30.905138+00:00
-- url     : https://prove2.me/submissions/acaeca6e-9f3a-443c-ae55-3825d29a04a9

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_37.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMulPowMemOOfIsAffineOpen
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
import Definitions.hex_d9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGlobalGenerators
import Theorems.hex_be.hex_1c.Thm_GlobalTheory_ZH_GlobalGen_sum_eq_zero_of_mul
import Theorems.hex_9f.hex_45.Thm_GlobalTheory_ZH_GlobalGen_chi_add
import Theorems.hex_65.hex_e0.Thm_GlobalTheory_ZH_GlobalGen_chi_zero
import Theorems.hex_75.hex_bf.Thm_GlobalTheory_ZH_GlobalGen_chi_ne_one
import Theorems.hex_39.hex_cf.Thm_GlobalTheory_ZH_GlobalGen_proj_eq
import Theorems.hex_34.hex_8b.Thm_GlobalTheory_ZH_GlobalGen_isUnit_card
import Theorems.hex_8e.hex_9f.Thm_GlobalTheory_ZH_GlobalGen_smul_eq_zero_of_forall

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.GlobalGen
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω)
variable {S}
namespace GlobalTheory.ZH.GlobalGen
theorem _root_.solution [IsDomain o] {T : AddSubgroup S.Gam} (hT : S.IsoFree T) [Fintype (T →+ ZMod S.N)] :
    ∑ c, S.proj T c = 1 := by
  have := Fintype.ofFinite T
  simp only [proj_eq]
  rw [← Finset.smul_sum, Finset.sum_comm]
  have e1 : ∀ t : T, ∑ c : T →+ ZMod S.N, chi S (c t) • S.ρ t =
      (∑ c : T →+ ZMod S.N, chi S (c t)) • (1 : Matrix S.J S.J o) := by
    intro t
    rw [← Finset.sum_smul]
    by_cases h : ∀ c : T →+ ZMod S.N, c t = 0
    · rw [S.ρ_one _ (smul_eq_zero_of_forall hT t h)]
    · obtain ⟨c, hc⟩ := not_forall.1 h
      rw [sum_eq_zero_of_mul (fun c : T →+ ZMod S.N => chi S (c t)) (fun a b => chi_add S _ _) (chi_ne_one S hc),
        zero_smul, zero_smul]
  have e2 : ∑ c : T →+ ZMod S.N, ∑ t : T, chi S (c t) = Nat.card T := by
    rw [Finset.sum_eq_single 0]
    · simp [chi_zero]
    · intro c _ hc
      obtain ⟨t, ht⟩ := DFunLike.ne_iff.1 hc
      exact sum_eq_zero_of_mul (fun t : T => chi S (c t)) (fun a b => by rw [map_add, chi_add]) (chi_ne_one S ht)
    · simp
  simp only [e1]
  rw [← Finset.sum_smul, Finset.sum_comm, e2, smul_smul, Ring.inverse_mul_cancel _ (isUnit_card hT), one_smul]
end GlobalTheory.ZH.GlobalGen
