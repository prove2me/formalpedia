-- Prove2me | solution 1 for GlobalTheory.HL.CoordInnerSnd.isInner_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:15:54.466265+00:00
-- url     : https://prove2.me/submissions/8e88cb3d-a236-435a-ad9b-ead75be1bcaf

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_5b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GgNone
import Definitions.hex_40.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanToZero
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPrincipalIdealRingOfHenselian
import Definitions.hex_e4.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairCoordinatesTransportInnerLattices
import Theorems.hex_0e.hex_7d.Thm_GlobalTheory_HL_CoordInnerSnd_X_le_perp
import Theorems.hex_7e.hex_1d.Thm_GlobalTheory_HL_CoordInnerSnd_mkW_eq
import Theorems.hex_33.hex_31.Thm_GlobalTheory_HL_CoordInnerSnd_sec_inj
import Theorems.hex_86.hex_15.Thm_GlobalTheory_HL_CoordInnerSnd_mem_pre
import Theorems.hex_3e.hex_8e.Thm_GlobalTheory_HL_CoordInnerSnd_coe_mem_pre
import Theorems.hex_b3.hex_00.Thm_GlobalTheory_HL_CoordInnerSnd_prim_iff
import Theorems.hex_19.hex_84.Thm_GlobalTheory_HL_CoordInnerSnd_mem_inn
import Theorems.hex_23.hex_06.Thm_GlobalTheory_HL_CoordInnerSnd_inn_inf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a7.hex_58.Thm_GlobalTheory_HL_CoordUnip_mem_X
import Theorems.hex_e9.hex_83.Thm_GlobalTheory_HL_CoordUnip_mem_perp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.CoordInnerSnd
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
variable (Fr : LocNG.FrameD H r)
variable {P : LocNG.FPair H r} {S : Frames M.L r k} (c : Coord P S)
variable (g : Fin (r + 1) → S.V) (gs : Fin r → S.V)
namespace GlobalTheory.HL.CoordInnerSnd
theorem _root_.solution (hcj : ∀ x ∈ M.L.O, M.L.cj x ∈ M.L.O) (hpir : IsPrincipalIdealRing M.L.O)
    (hT : Fr.T ≠ 0) (hg : ∀ a, g a = c.e (Fr.f a)) (hgs : ∀ a, gs a = c.e (Fr.es a))
    (L : Submodule M.L.O (H.Wb Fr.f)) : Fr.IsInner L ↔ S.IsInner g gs (c.inn Fr.f L) := by
  have hsw : ∀ x y, H.h x y ∈ M.L.O → H.h y x ∈ M.L.O := fun x y h => by
    rw [H.h_herm]; exact hcj _ h
  have hfg : L.FG ↔ (c.inn Fr.f L ⊓
      (perp M.L S.Hm (Submodule.span E (Set.range gs))).restrictScalars M.L.O).FG := by
    rw [inn_inf Fr c gs hgs]
    constructor
    · intro h; exact (h.map _).map _
    · intro h
      exact Submodule.fg_of_fg_map_injective ((sec Fr).restrictScalars M.L.O) (sec_inj Fr)
        (Submodule.fg_of_fg_map_injective ((c.e : V →ₗ[E] S.V).restrictScalars M.L.O) c.e.injective h)
  have hsd : (∀ x : ↥(H.perp (H.X Fr.f)),
      H.mkW Fr.f x ∈ L ↔ ∀ y : ↥(H.perp (H.X Fr.f)), H.mkW Fr.f y ∈ L → H.h x y ∈ M.L.O) ↔
      ∀ y ∈ perp M.L S.Hm (S.spanTo g r), (∀ x ∈ c.inn Fr.f L, S.h x y ∈ M.L.O) ↔ y ∈ c.inn Fr.f L := by
    have key : ∀ x : ↥(H.perp (H.X Fr.f)),
        (∀ y : ↥(H.perp (H.X Fr.f)), H.mkW Fr.f y ∈ L → H.h x y ∈ M.L.O) ↔
          ∀ y ∈ c.inn Fr.f L, S.h y (c.e x) ∈ M.L.O := by
      intro x
      constructor
      · intro h y hy
        obtain ⟨y, rfl⟩ := c.e.surjective y
        obtain ⟨hy, hL⟩ := (mem_pre Fr L y).1 ((mem_inn Fr c L y).1 hy)
        rw [c.h_eq]
        exact hsw _ _ (h ⟨y, hy⟩ hL)
      · intro h y hy
        have := h _ ((mem_inn Fr c L y).2 ((coe_mem_pre Fr L y).2 hy))
        rw [c.h_eq] at this
        exact hsw _ _ this
    constructor
    · intro h y hy
      obtain ⟨y, rfl⟩ := c.e.surjective y
      have hy' := (CoordUnip.mem_perp S c.e Fr g c.h_eq hg y).2 hy
      exact ((key ⟨y, hy'⟩).symm.trans (h ⟨y, hy'⟩).symm).trans
        ((coe_mem_pre Fr L ⟨y, hy'⟩).symm.trans (mem_inn Fr c L y).symm)
    · intro h x
      rw [key, h _ ((CoordUnip.mem_perp S c.e Fr g c.h_eq hg x).1 x.2), mem_inn, coe_mem_pre]
  have hz : g (Fin.last r) ∈ c.inn Fr.f L ↔ H.mkW Fr.f ⟨Fr.z, z_perp Fr⟩ ∈ L := by
    rw [hg, mem_inn]
    exact coe_mem_pre Fr L ⟨Fr.z, z_perp Fr⟩
  have hy : (∃ y ∈ pre Fr L, H.h Fr.z y = 1) ↔ ∃ y ∈ c.inn Fr.f L, S.h (g (Fin.last r)) y = 1 := by
    rw [hg]
    constructor
    · rintro ⟨y, hy, h⟩
      exact ⟨c.e y, (mem_inn Fr c L y).2 hy, (c.h_eq _ _).trans h⟩
    · rintro ⟨y, hy, h⟩
      obtain ⟨y, rfl⟩ := c.e.surjective y
      exact ⟨y, (mem_inn Fr c L y).1 hy, (c.h_eq _ _).symm.trans h⟩
  constructor
  · rintro ⟨h1, h2, ⟨_, _⟩, rfl, h3, h4⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_, hfg.1 h1, hsd.1 h2, hz.2 h3,
      hy.1 ((prim_iff Fr hcj hpir hT L h2 h3).1 h4)⟩
    · obtain ⟨x, rfl⟩ := c.e.surjective x
      have hx' := (CoordUnip.mem_X S c.e Fr g hg x).2 hx
      rw [mem_inn, mem_pre]
      refine ⟨X_le_perp Fr hx', ?_⟩
      rw [(mkW_eq Fr _ 0).2 (by simpa using hx'), map_zero]
      exact zero_mem _
    · obtain ⟨x, rfl⟩ := c.e.surjective x
      obtain ⟨hx', -⟩ := (mem_pre Fr L x).1 ((mem_inn Fr c L x).1 hx)
      exact (CoordUnip.mem_perp S c.e Fr g c.h_eq hg x).1 hx'
  · rintro ⟨-, -, h1, h2, h3, h4⟩
    exact ⟨hfg.2 h1, hsd.2 h2, ⟨Fr.z, z_perp Fr⟩, rfl, hz.1 h3,
      (prim_iff Fr hcj hpir hT L (hsd.2 h2) (hz.1 h3)).2 (hy.2 h4)⟩
end GlobalTheory.HL.CoordInnerSnd
