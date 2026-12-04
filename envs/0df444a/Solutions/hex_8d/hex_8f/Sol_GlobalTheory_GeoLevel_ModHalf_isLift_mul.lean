-- Prove2me | solution 1 for GlobalTheory.GeoLevel.ModHalf.isLift_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:38:18.866323+00:00
-- url     : https://prove2.me/submissions/9e9a5e6c-f8c9-4b93-954c-ff23673fc7e8

import Mathlib
import Definitions.hex_39.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPinnedOfIsUnf
import Definitions.hex_ed.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelGroupLiftExistsStatement
import Definitions.hex_7b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelLiftFiniteCongruenceStatement
import Definitions.hex_c0.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MarkingComponentUniqueFrameUniqueArithmeticGroup
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
import Definitions.hex_69.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedLatticeMapExists
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke.LatticeBasisLifts GlobalTheory.GeoLevel
open GlobalTheory.Member (FinCong IotaOK)
open GlobalTheory.LevelCusp (IsMatch)
open GlobalTheory.Dict (castFr)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GeoLevel GlobalTheory.GeoLevel.ModHalf
namespace GlobalTheory.GeoLevel.ModHalf
theorem _root_.solution {D : D7} {V : HSp D} {r : ℕ} {hr : V.rank = r} {β : GL (Fin r) (EAf D)}
    {Pg : Finset (Formalism.L2.DIV.Pl D.host.E)} {g h : Formalism.L2.DIV.G0 Pg r} {κ κ' : GA D V}
    (h1 : IsLift V hr β Pg g κ) (h2 : IsLift V hr β Pg h κ') : IsLift V hr β Pg (g * h) (κ * κ') := by
  obtain ⟨a1, b1, c1⟩ := h1
  obtain ⟨a2, b2, c2⟩ := h2
  refine ⟨mul_mem a1 a2, by rw [map_mul]; exact mul_mem b1 b2, fun w => ?_⟩
  have : (⟨finR V hr (κ * κ'), by rw [map_mul]; exact mul_mem b1 b2⟩ : Formalism.L2.DIV.St β) =
      ⟨finR V hr κ, b1⟩ * ⟨finR V hr κ', b2⟩ := Subtype.ext (map_mul _ _ _)
  rw [this, map_mul, c1, c2]; rfl
end GlobalTheory.GeoLevel.ModHalf
