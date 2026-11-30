-- Prove2me | solution 1 for GlobalTheory.ZH.GlobalGen.proj_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:37:50.315867+00:00
-- url     : https://prove2.me/submissions/6e93e84f-d28d-43d8-b224-f9853d421aba

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_37.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMulPowMemOOfIsAffineOpen
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
import Definitions.hex_d9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGlobalGenerators
import Theorems.hex_9f.hex_45.Thm_GlobalTheory_ZH_GlobalGen_chi_add
import Theorems.hex_39.hex_cf.Thm_GlobalTheory_ZH_GlobalGen_proj_eq
import Theorems.hex_34.hex_8b.Thm_GlobalTheory_ZH_GlobalGen_isUnit_card
import Theorems.hex_a1.hex_ec.Thm_P2M_GlobalTheory_ZH_GlobalGen___mul___7a3b6cd67bb1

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
theorem _root_.solution {T : AddSubgroup S.Gam} (hT : S.IsoFree T) (c : T →+ ZMod S.N) :
    S.proj T c * S.proj T c = S.proj T c := by
  have := Fintype.ofFinite T
  have e : (∑ t : T, chi S (c t) • S.ρ t) * (∑ t : T, chi S (c t) • S.ρ t) =
      (Nat.card T : o) • ∑ t : T, chi S (c t) • S.ρ t := by
    rw [Finset.sum_mul, Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addLeft s) fun t : T => chi S (c t) • S.ρ t]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [smul_mul_smul_comm, ρ_mul_ρ hT, ← chi_add, ← map_add]
    rfl
  rw [proj_eq, smul_mul_smul_comm, e, smul_smul, _root_.mul_assoc, Ring.inverse_mul_cancel _ (isUnit_card hT),
    _root_.mul_one]
end GlobalTheory.ZH.GlobalGen
