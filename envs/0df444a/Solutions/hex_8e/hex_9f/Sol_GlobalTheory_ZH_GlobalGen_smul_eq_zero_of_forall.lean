-- Prove2me | solution 1 for GlobalTheory.ZH.GlobalGen.smul_eq_zero_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:37:51.786405+00:00
-- url     : https://prove2.me/submissions/e50f7073-1138-420b-903e-f6bbb50fb6ab

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_37.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMulPowMemOOfIsAffineOpen
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
import Definitions.hex_d9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGlobalGenerators
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp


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
theorem _root_.solution {T : AddSubgroup S.Gam} (hT : S.IsoFree T) (t : T)
    (h : ∀ c : T →+ ZMod S.N, c t = 0) : S.r • (t : S.Gam) = 0 := by
  obtain ⟨d, ⟨e⟩⟩ := hT.2
  have h1 : S.r • t = 0 := by
    apply e.injective
    rw [map_nsmul, map_zero]
    funext i
    have h2 := h (((ZMod.castHom (dvd_mul_left S.N S.r) (ZMod S.N)).toAddMonoidHom.comp
      (Pi.evalAddMonoidHom (fun _ => ZMod (S.r * S.N)) i)).comp e.toAddMonoidHom)
    have h3 : ZMod.castHom (dvd_mul_left S.N S.r) (ZMod S.N) (e t i) = 0 := h2
    rw [← ZMod.natCast_zmod_val (e t i), map_natCast, ZMod.natCast_eq_zero_iff] at h3
    obtain ⟨m, hm⟩ := h3
    rw [Pi.smul_apply, Pi.zero_apply, ← ZMod.natCast_zmod_val (e t i), hm, nsmul_eq_mul, ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff, ← _root_.mul_assoc]
    exact dvd_mul_right _ _
  exact congrArg Subtype.val h1
end GlobalTheory.ZH.GlobalGen
