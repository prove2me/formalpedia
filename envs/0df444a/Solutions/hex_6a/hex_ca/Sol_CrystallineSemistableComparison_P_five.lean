-- Prove2me | solution 1 for CrystallineSemistableComparison.P.five
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:24:32.734462+00:00
-- url     : https://prove2.me/submissions/71b5bb11-d3b5-476f-bbb4-d255e1c911d7

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Theorems.hex_6e.hex_09.Thm_CrystallineSemistableComparison_CechClassBoundaries_pow3
import Theorems.hex_8a.hex_d4.Thm_CrystallineSemistableComparison_CechClassBoundaries_sqH
import Theorems.hex_8d.hex_06.Thm_CrystallineSemistableComparison_CechClassBoundaries_dnat
import Theorems.hex_23.hex_0b.Thm_CrystallineSemistableComparison_P_les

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
open CrystallineSemistableComparison.CechClassBoundaries
namespace CrystallineSemistableComparison.P
theorem _root_.solution : ∀ {R : Type} [CommRing R] {K : Cx.{w} R} {L : Cx.{w'} R} {M : Cx.{w''} R} (f : Cx.Hom K L (RingHom.id R)) (g : Cx.Hom L M (RingHom.id R)) (hf : ∀ n, Function.Injective (f.f n)) (hfg : ∀ n, Function.Exact (f.f n) (g.f n)) (hg : ∀ n, Function.Surjective (g.f n)) {K' : Cx.{t} R} {L' : Cx.{t'} R} {M' : Cx.{u} R} (f' : Cx.Hom K' L' (RingHom.id R)) (g' : Cx.Hom L' M' (RingHom.id R)) (hf' : ∀ n, Function.Injective (f'.f n)) (hfg' : ∀ n, Function.Exact (f'.f n) (g'.f n)) (hg' : ∀ n, Function.Surjective (g'.f n)) (a : Cx.Hom K K' (RingHom.id R)) (b : Cx.Hom L L' (RingHom.id R)) (c : Cx.Hom M M' (RingHom.id R)) (hab : ∀ n x, b.f n (f.f n x) = f'.f n (a.f n x)) (hbc : ∀ n x, c.f n (g.f n x) = g'.f n (b.f n x)) (s : R), ((∀ n, UpTo s (a.mapH n)) → (∀ n, UpTo s (c.mapH n)) → ∀ n, UpTo (s ^ 3) (b.mapH n)) ∧ ((∀ n, UpTo s (b.mapH n)) → (∀ n, UpTo s (c.mapH n)) → ∀ n, UpTo (s ^ 3) (a.mapH n)) ∧ ((∀ n, UpTo s (a.mapH n)) → (∀ n, UpTo s (b.mapH n)) → ∀ n, UpTo (s ^ 3) (c.mapH n)) := by
  intro R _ K L M f g hf hfg hg K' L' M' f' g' hf' hfg' hg' a b c hab hbc s
  obtain ⟨δ, hδ, i0, e1, e2, e3⟩ := CrystallineSemistableComparison.P.les f g hf hfg hg
  obtain ⟨δ', hδ', i0', e1', e2', e3'⟩ := CrystallineSemistableComparison.P.les f' g' hf' hfg' hg'
  have sq1 : ∀ n k, b.mapH n (f.mapH n k) = f'.mapH n (a.mapH n k) := sqH f b a f' hab
  have sq2 : ∀ n z, c.mapH n (g.mapH n z) = g'.mapH n (b.mapH n z) := sqH g c b g' hbc
  have sq3 : ∀ n w, δ' n (c.mapH n w) = a.mapH (n + 1) (δ n w) :=
    dnat f g hf hfg hg f' g' a b c hab hbc δ δ' hδ hδ'
  refine ⟨fun ha hc n => ⟨fun z hz => ?_, fun z' => ?_⟩, fun hb hc n => ⟨fun k hk => ?_, fun k' => ?_⟩,
    fun ha hb n => ⟨fun w hw => ?_, fun w' => ?_⟩⟩
  ·
    have h1 : c.mapH n (g.mapH n z) = 0 := by rw [sq2, hz, map_zero]
    have h2 := (hc n).1 _ h1
    rw [← map_smul (g.mapH n)] at h2
    obtain ⟨k, hk⟩ := (e1 n _).1 h2
    have h3 : f'.mapH n (a.mapH n k) = 0 := by rw [← sq1, hk, map_smul, hz, smul_zero]
    cases n with
    | zero =>
      have h4 : a.mapH 0 k = 0 := (injective_iff_map_eq_zero _).1 i0' _ h3
      have h5 := (ha 0).1 _ h4
      rw [pow3, ← hk, ← map_smul (f.mapH 0), ← map_smul (f.mapH 0), h5, smul_zero, map_zero]
    | succ j =>
      obtain ⟨w', hw'⟩ := (e3' j _).1 h3
      obtain ⟨w, hw⟩ := (hc j).2 w'
      have h6 : a.mapH (j + 1) (s • k - δ j w) = 0 := by
        rw [map_sub, map_smul, ← sq3, hw, map_smul, hw', sub_self]
      have h7 := (ha (j + 1)).1 _ h6
      rw [smul_sub, sub_eq_zero] at h7
      have h8 : f.mapH (j + 1) (δ j w) = 0 := (e3 j _).2 ⟨w, rfl⟩
      rw [pow3, ← hk, ← map_smul (f.mapH (j + 1)), ← map_smul (f.mapH (j + 1)), h7, map_smul, h8, smul_zero]
  ·
    obtain ⟨w, hw⟩ := (hc n).2 (g'.mapH n z')
    have h1 : a.mapH (n + 1) (δ n w) = 0 := by rw [← sq3, hw, map_smul, (e2' n _).2 ⟨z', rfl⟩, smul_zero]
    have h2 := (ha (n + 1)).1 _ h1
    rw [← map_smul (δ n)] at h2
    obtain ⟨z, hz⟩ := (e2 n _).1 h2
    have h3 : g'.mapH n (b.mapH n z - s ^ 2 • z') = 0 := by
      rw [map_sub, ← sq2, hz, map_smul, hw, map_smul, smul_smul, pow_two, sub_self]
    obtain ⟨k', hk'⟩ := (e1' n _).1 h3
    obtain ⟨k, hk⟩ := (ha n).2 k'
    refine ⟨s • z - f.mapH n k, ?_⟩
    rw [map_sub, map_smul, sq1, hk, map_smul, hk', smul_sub, sub_sub_cancel, smul_smul, ← pow_succ']
  ·
    have h1 : b.mapH n (f.mapH n k) = 0 := by rw [sq1, hk, map_zero]
    have h2 := (hb n).1 _ h1
    rw [← map_smul (f.mapH n)] at h2
    cases n with
    | zero =>
      have h3 : s • k = 0 := (injective_iff_map_eq_zero _).1 i0 _ h2
      rw [pow3, h3, smul_zero, smul_zero]
    | succ j =>
      obtain ⟨w, hw⟩ := (e3 j _).1 h2
      have h3 : δ' j (c.mapH j w) = 0 := by rw [sq3, hw, map_smul, hk, smul_zero]
      obtain ⟨z', hz'⟩ := (e2' j _).1 h3
      obtain ⟨z, hz⟩ := (hb j).2 z'
      have h4 : c.mapH j (g.mapH j z - s • w) = 0 := by
        rw [map_sub, sq2, hz, map_smul, hz', map_smul, sub_self]
      have h5 := (hc j).1 _ h4
      rw [smul_sub, sub_eq_zero] at h5
      rw [pow3, ← hw, ← map_smul (δ j), ← map_smul (δ j), ← h5, ← map_smul (g.mapH j), (e2 j _).2 ⟨_, rfl⟩]
  ·
    obtain ⟨z, hz⟩ := (hb n).2 (f'.mapH n k')
    have h1 : c.mapH n (g.mapH n z) = 0 := by
      rw [sq2, hz, map_smul, (e1' n _).2 ⟨k', rfl⟩, smul_zero]
    have h2 := (hc n).1 _ h1
    rw [← map_smul (g.mapH n)] at h2
    obtain ⟨k, hk⟩ := (e1 n _).1 h2
    have h3 : f'.mapH n (a.mapH n k - s ^ 2 • k') = 0 := by
      rw [map_sub, ← sq1, hk, map_smul, hz, map_smul, smul_smul, pow_two, sub_self]
    cases n with
    | zero =>
      have h4 := (injective_iff_map_eq_zero _).1 i0' _ h3
      rw [sub_eq_zero] at h4
      refine ⟨s • k, ?_⟩
      rw [map_smul, h4, smul_smul, ← pow_succ']
    | succ j =>
      obtain ⟨w', hw'⟩ := (e3' j _).1 h3
      obtain ⟨w, hw⟩ := (hc j).2 w'
      refine ⟨s • k - δ j w, ?_⟩
      rw [map_sub, map_smul, ← sq3, hw, map_smul, hw', smul_sub, sub_sub_cancel, smul_smul, ← pow_succ']
  ·
    have h1 : a.mapH (n + 1) (δ n w) = 0 := by rw [← sq3, hw, map_zero]
    have h2 := (ha (n + 1)).1 _ h1
    rw [← map_smul (δ n)] at h2
    obtain ⟨z, hz⟩ := (e2 n _).1 h2
    have h3 : g'.mapH n (b.mapH n z) = 0 := by rw [← sq2, hz, map_smul, hw, smul_zero]
    obtain ⟨k', hk'⟩ := (e1' n _).1 h3
    obtain ⟨k, hk⟩ := (ha n).2 k'
    have h4 : b.mapH n (s • z - f.mapH n k) = 0 := by
      rw [map_sub, map_smul, sq1, hk, map_smul, hk', sub_self]
    have h5 := (hb n).1 _ h4
    rw [smul_sub, sub_eq_zero] at h5
    rw [pow3, ← hz, ← map_smul (g.mapH n), ← map_smul (g.mapH n), h5, map_smul, (e1 n _).2 ⟨k, rfl⟩, smul_zero]
  ·
    obtain ⟨k, hk⟩ := (ha (n + 1)).2 (δ' n w')
    have h1 : b.mapH (n + 1) (f.mapH (n + 1) k) = 0 := by
      rw [sq1, hk, map_smul, (e3' n _).2 ⟨w', rfl⟩, smul_zero]
    have h2 := (hb (n + 1)).1 _ h1
    rw [← map_smul (f.mapH (n + 1))] at h2
    obtain ⟨w, hw⟩ := (e3 n _).1 h2
    have h3 : δ' n (c.mapH n w - s ^ 2 • w') = 0 := by
      rw [map_sub, sq3, hw, map_smul, hk, map_smul, smul_smul, pow_two, sub_self]
    obtain ⟨z', hz'⟩ := (e2' n _).1 h3
    obtain ⟨z, hz⟩ := (hb n).2 z'
    refine ⟨s • w - g.mapH n z, ?_⟩
    rw [map_sub, map_smul, sq2, hz, map_smul, hz', smul_sub, sub_sub_cancel, smul_smul, ← pow_succ']
end CrystallineSemistableComparison.P
