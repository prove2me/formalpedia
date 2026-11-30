-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.CubicalSymmetricTriv.IsBiextTriv.axes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:11:01.066108+00:00
-- url     : https://prove2.me/submissions/a1779b2e-7a2f-416c-979f-5a96ec18f82c

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_CubicalSymmetricTriv
import Theorems.hex_d0.hex_5f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_face__944b82dcaa95
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV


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
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CubicalSymmetricTriv
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {S : Scheme.{0}} {H G : Over S} [GrpObj H] [IsCommMonObj H] [GrpObj G] [IsCommMonObj G]
namespace GlobalTheory.IndefiniteRowSideFullHecke.CubicalSymmetricTriv
namespace IsBiextTriv
theorem _root_.solution {L : RigLB G} {c : CubicalStr G L} {i : H ⟶ G} [IsMonHom i]
    {s : LB.Gen (lamOn i L.L)} (h : IsBiextTriv c i s) {T : Over S} {z : T.left}
    {J : (T.left ⟶ G.left) → L.L.ι} (hJ : Good L.L z J) (t : T ⟶ H) (x : T ⟶ G) :
    lamV s z J 1 x = 1 ∧ lamV s z J t 1 = 1 := by
  have a := h.law₁ T z J hJ 1 1 x
  have b := h.law₂ T z J hJ t 1 1
  have e : (1 : T ⟶ H) ≫ i = 1 := by simp [Hom.one_def]
  rw [e, (isCub_cubV c hJ).face, _root_.mul_one, _root_.one_mul] at a
  rw [(isCub_cubV c hJ).face₃, _root_.mul_one, _root_.one_mul] at b
  exact ⟨left_eq_mul.1 a, left_eq_mul.1 b⟩
end IsBiextTriv
end GlobalTheory.IndefiniteRowSideFullHecke.CubicalSymmetricTriv
