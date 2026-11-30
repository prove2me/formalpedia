-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxff.cx_bilin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:34:41.493762+00:00
-- url     : https://prove2.me/submissions/0bb144c1-681b-412d-8bb7-ebd3f5419a18

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_f8.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TotalComplexPairingSign
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Theorems.hex_f2.hex_49.Thm_CrystallineSemistableComparison_P_cxcup_cls
import Theorems.hex_f4.hex_67.Thm_CrystallineSemistableComparison_Auxff_closed
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxff
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.CH
namespace CrystallineSemistableComparison.Auxff
theorem _root_.solution {R : Type} [CommRing R] {K : Cx.{w} R} {L : Cx.{w'} R} {M : Cx.{w''} R} (Q : CxPairing K L M)
    {p q n : ℕ} (h : p + q = n) : ∃ b : K.H p →ₗ[R] L.H q →ₗ[R] M.H n, ∀ x y, b x y = Q.cup h x y := by
  have cc : ∀ (a : K.X p) (b : L.X q) ha hb, Q.cup h (K.cls a ha) (L.cls b hb) = M.cls (Q.μ h a b) (closed Q h a b ha hb) :=
    fun a b ha hb => CrystallineSemistableComparison.P.cxcup_cls Q h a b ha hb _
  refine ⟨LinearMap.mk₂ R (fun x y => Q.cup h x y) ?_ ?_ ?_ ?_, fun x y => rfl⟩
  · intro x x' y
    obtain ⟨a, ha, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj K p).1 x
    obtain ⟨a', ha', rfl⟩ := (CrystallineSemistableComparison.P.cls_surj K p).1 x'
    obtain ⟨b, hb, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj L q).1 y
    have hs : K.d p (a + a') = 0 := by rw [map_add, ha, ha', add_zero]
    rw [← (CrystallineSemistableComparison.P.cls_surj K p).2.2.2.1 a a' ha ha' hs, cc, cc, cc]
    simp only [map_add, LinearMap.add_apply]
    exact (CrystallineSemistableComparison.P.cls_surj M n).2.2.2.1 _ _ _ _ _
  · intro r x y
    obtain ⟨a, ha, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj K p).1 x
    obtain ⟨b, hb, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj L q).1 y
    have hs : K.d p (r • a) = 0 := by rw [map_smul, ha, smul_zero]
    rw [← (CrystallineSemistableComparison.P.cls_surj K p).2.2.2.2 r a ha hs, cc, cc]
    simp only [map_smul, LinearMap.smul_apply]
    exact (CrystallineSemistableComparison.P.cls_surj M n).2.2.2.2 _ _ _ _
  · intro x y y'
    obtain ⟨a, ha, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj K p).1 x
    obtain ⟨b, hb, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj L q).1 y
    obtain ⟨b', hb', rfl⟩ := (CrystallineSemistableComparison.P.cls_surj L q).1 y'
    have hs : L.d q (b + b') = 0 := by rw [map_add, hb, hb', add_zero]
    rw [← (CrystallineSemistableComparison.P.cls_surj L q).2.2.2.1 b b' hb hb' hs, cc, cc, cc]
    simp only [map_add]
    exact (CrystallineSemistableComparison.P.cls_surj M n).2.2.2.1 _ _ _ _ _
  · intro r x y
    obtain ⟨a, ha, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj K p).1 x
    obtain ⟨b, hb, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj L q).1 y
    have hs : L.d q (r • b) = 0 := by rw [map_smul, hb, smul_zero]
    rw [← (CrystallineSemistableComparison.P.cls_surj L q).2.2.2.2 r b hb hs, cc, cc]
    simp only [map_smul]
    exact (CrystallineSemistableComparison.P.cls_surj M n).2.2.2.2 _ _ _ _
end CrystallineSemistableComparison.Auxff
