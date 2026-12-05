-- Prove2me | solution 1 for GlobalTheory.T.quotient_reduction_bijective_of_flat
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:09:55.267492+00:00
-- url     : https://prove2.me/submissions/0da5a8aa-9fd9-4176-adb2-0fbe8a4c97eb

import Mathlib
import Definitions.hex_c0.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientReductionBijectiveOfFlat
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_e8.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientReductionBijectiveOfFlatStatement
import Theorems.hex_69.hex_f0.Thm_GlobalTheory_CompanionTheory_QredFlat_B_ker
import Theorems.hex_2c.hex_e7.Thm_GlobalTheory_CompanionTheory_QredFlat_B_shD
import Theorems.hex_15.hex_11.Thm_GlobalTheory_CompanionTheory_QredFlat_cone_B_fst
import Theorems.hex_5b.hex_75.Thm_GlobalTheory_CompanionTheory_QredFlat_flat_cone
import Theorems.hex_d9.hex_f6.Thm_GlobalTheory_CompanionTheory_QredFlat_flat_quo
import Theorems.hex_46.hex_ce.Thm_GlobalTheory_CompanionTheory_QredFlat_mem_lp
import Theorems.hex_5c.hex_42.Thm_GlobalTheory_CompanionTheory_QredFlat_prj_B
import Theorems.hex_a8.hex_1c.Thm_GlobalTheory_CompanionTheory_QredFlat_prj_surj
import Theorems.hex_9b.hex_37.Thm_GlobalTheory_CompanionTheory_QredFlat_prj_zero
import Theorems.hex_58.hex_a1.Thm_GlobalTheory_CompanionTheory_QredFlat_redg_B
import Theorems.hex_49.hex_d1.Thm_GlobalTheory_CompanionTheory_QredFlat_redg_shD
import Theorems.hex_0e.hex_12.Thm_GlobalTheory_CompanionTheory_QredFlat_redg_surj
import Theorems.hex_eb.hex_a3.Thm_GlobalTheory_CompanionTheory_QredFlat_redg_zero
import Theorems.hex_99.hex_ff.Thm_GlobalTheory_CompanionTheory_QredFlat_shD_B
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Ls CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LsG
namespace GlobalTheory.CompanionTheory.QredFlat
variable {W : Type} [CommRing W]
theorem cone_exact {K L : Cx.{1} W} (f : Cx.Hom K L (RingHom.id W))
    (hb : ∀ j, Function.Bijective (f.mapH j)) (n : ℕ) (x : (cone f).X n) (hx : (cone f).d n x = 0) :
    x ∈ (cone f).B n := by
  obtain ⟨x1, x2⟩ := x
  have h1 : K.d n x1 = 0 := congrArg Prod.fst hx
  have h2 : gf f n x1 - shD L n x2 = 0 := congrArg Prod.snd hx
  have h2' : f.f n x1 = sdL L n x2 := sub_eq_zero.1 h2
  have h3 : f.mapH n (K.cls x1 h1) = 0 := (Submodule.Quotient.mk_eq_zero ((L.B n).submoduleOf (L.Z n))).2 (by
    change f.f n x1 ∈ L.B n
    rw [h2']
    exact shD_B L n x2)
  have h4 : x1 ∈ K.B n :=
    (Submodule.Quotient.mk_eq_zero ((K.B n).submoduleOf (K.Z n))).1
      ((injective_iff_map_eq_zero _).1 (hb n).1 _ h3)
  cases n with
  | zero =>
    have h5 : x1 = 0 := h4
    exact Prod.ext h5 rfl
  | succ n =>
    change L.X n at x2
    obtain ⟨w, hw⟩ := h4
    have hw' : K.d n w = x1 := hw
    have h2'' : f.f (n + 1) x1 = L.d n x2 := h2'
    have h5 : L.d n (x2 - f.f n w) = 0 := by
      rw [map_sub, f.comm, hw', h2'', sub_self]
    obtain ⟨c, hc⟩ := (hb n).2 (L.cls _ h5)
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have h6 : f.f n z.1 - (x2 - f.f n w) ∈ L.B n :=
      (Submodule.Quotient.eq ((L.B n).submoduleOf (L.Z n))).1 hc
    obtain ⟨t, ht⟩ := B_shD L n _ h6
    refine ⟨(w + z.1, t), Prod.ext ?_ ?_⟩
    · change K.d n (w + z.1) = x1
      rw [map_add, hw', LinearMap.mem_ker.1 z.2, add_zero]
    · change f.f n (w + z.1) - sdL L n t = x2
      rw [ht, map_add]
      abel
end GlobalTheory.CompanionTheory.QredFlat
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Ls CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LsG
namespace GlobalTheory.CompanionTheory.QredFlat
variable {W : Type} [CommRing W]
theorem exact_quo (D : Cx.{1} W) (l m : ℕ) (hF : FlatL l m D)
    (hE : ∀ n (x : D.X n), D.d n x = 0 → x ∈ D.B n) :
    ∀ n c, c ≤ m → ∀ x : D.X n, D.d n x ∈ lpow (W := W) l (D.X (n + 1)) c →
      ∃ u : D.X n, ∃ v ∈ D.B n, x = ((l : W) ^ c) • u + v := by
  have key : ∀ n c, c ≤ m → ∀ x : D.X n, D.d n x ∈ lpow (W := W) l (D.X (n + 1)) c →
      D.d n (((l : W) ^ (m - c)) • x) = 0 := by
    intro n c hc x hx
    obtain ⟨y, hy⟩ := mem_lp.1 hx
    rw [map_smul, ← hy, smul_smul, ← pow_add, Nat.sub_add_cancel hc]
    exact (hF (n + 1)).1 y
  intro n
  induction n with
  | zero =>
    intro c hc x hx
    have h0 : ((l : W) ^ (m - c)) • x = 0 := hE 0 _ (key 0 c hc x hx)
    obtain ⟨u, hu⟩ := mem_lp.1 ((hF 0).2 c (m - c) (by omega) x h0)
    exact ⟨u, 0, Submodule.zero_mem _, by rw [add_zero, hu]⟩
  | succ n ih =>
    intro c hc x hx
    obtain ⟨w, hw⟩ := hE (n + 1) _ (key (n + 1) c hc x hx)
    have hw' : D.d n w = ((l : W) ^ (m - c)) • x := hw
    obtain ⟨u, v, hv, e⟩ := ih (m - c) (Nat.sub_le _ _) w (by rw [hw']; exact mem_lp.2 ⟨x, rfl⟩)
    have hd : D.d n w = ((l : W) ^ (m - c)) • D.d n u := by
      rw [e, map_add, B_ker D n v hv, add_zero, map_smul]
    have h1 : ((l : W) ^ (m - c)) • (x - D.d n u) = 0 := by
      rw [smul_sub, ← hw', hd, sub_self]
    obtain ⟨t, ht⟩ := mem_lp.1 ((hF (n + 1)).2 c (m - c) (by omega) _ h1)
    exact ⟨t, D.d n u, ⟨u, rfl⟩, by rw [ht]; abel⟩
end GlobalTheory.CompanionTheory.QredFlat
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Ls CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LsG
namespace GlobalTheory.CompanionTheory.QredFlat
variable {W : Type} [CommRing W]
theorem qred_bij : ∀ (W : Type) [CommRing W] (l : ℕ) (K L : Cx.{1} W) (m : ℕ)
    (f : Cx.Hom K (quo l L m) (RingHom.id W)), FlatL l m K → FlatL l (m + 1) L →
    (∀ j, Function.Bijective (f.mapH j)) →
    ∀ b (h : b ≤ m) j, Function.Bijective ((qred l f h).mapH j) := by
  intro W _ l K L m f hK hL hf b h j
  have E := exact_quo (cone f) l m (flat_cone f hK (flat_quo hL)) (cone_exact f hf)
  refine ⟨(injective_iff_map_eq_zero _).2 fun u hu => ?_, fun u => ?_⟩
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    obtain ⟨x, hx⟩ := prj_surj (l := l) K b j z.1
    have hz : (quo l K b).d j z.1 = 0 := z.2
    have hdx : K.d j x ∈ lpow (W := W) l (K.X (j + 1)) b :=
      (prj_zero K b _ _).1 (by rw [← (prj l K b).comm, hx]; exact hz)
    have hB : (qred l f h).f j z.1 ∈ (quo l L b).B j :=
      (Submodule.Quotient.mk_eq_zero (((quo l L b).B j).submoduleOf ((quo l L b).Z j))).1 hu
    rw [← hx] at hB
    obtain ⟨t, s, hts⟩ := redg_B L h j (f.f j x) hB
    obtain ⟨p, hp⟩ := mem_lp.1 hdx
    have hdc : (cone f).d j (x, t) ∈ lpow (W := W) l ((cone f).X (j + 1)) b :=
      mem_lp.2 ⟨(p, s), Prod.ext hp hts⟩
    obtain ⟨u1, v, hv, e⟩ := E j b h (x, t) hdc
    have e1 : x = ((l : W) ^ b) • u1.1 + v.1 := congrArg Prod.fst e
    refine (Submodule.Quotient.mk_eq_zero (((quo l K b).B j).submoduleOf ((quo l K b).Z j))).2 ?_
    change z.1 ∈ (quo l K b).B j
    have e2 : z.1 = (prj l K b).f j v.1 := by
      have e3 : (prj l K b).f j (((l : W) ^ b) • u1.1) = 0 := (prj_zero K b j _).2 ⟨u1.1, rfl⟩
      rw [← hx, e1, map_add, e3, zero_add]
    rw [e2]
    exact prj_B K b j _ (cone_B_fst f j v hv)
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    obtain ⟨w, hw⟩ := redg_surj (l := l) L h j z.1
    have hz : (quo l L b).d j z.1 = 0 := z.2
    have hdw : (quo l L m).d j w ∈ lpow (W := W) l ((quo l L m).X (j + 1)) b :=
      (redg_zero L h _ _).1 (by rw [← (redg l L h).comm, hw]; exact hz)
    obtain ⟨p, hp⟩ := mem_lp.1 hdw
    have hdc : (cone f).d (j + 1) ((0, w) : K.X (j + 1) × Sh (quo l L m) (j + 1)) ∈
        lpow (W := W) l ((cone f).X (j + 1 + 1)) b := by
      refine mem_lp.2 ⟨(0, -p), Prod.ext ?_ ?_⟩
      · change ((l : W) ^ b) • (0 : K.X (j + 1 + 1)) = K.d (j + 1) 0
        rw [smul_zero, map_zero]
      · change ((l : W) ^ b) • (-p) = (f.f (j + 1) 0) - (quo l L m).d j w
        rw [smul_neg, hp, map_zero, zero_sub]
    obtain ⟨⟨u1, u2⟩, v, ⟨⟨g1, g2⟩, rfl⟩, e⟩ := E (j + 1) b h (0, w) hdc
    change (quo l L m).X j at u2
    have e1 : 0 = ((l : W) ^ b) • u1 + K.d j g1 := congrArg Prod.fst e
    have e2 : w = ((l : W) ^ b) • u2 + (f.f j g1 - sdL (quo l L m) j g2) := congrArg Prod.snd e
    have hc : (quo l K b).d j ((prj l K b).f j g1) = 0 := by
      rw [(prj l K b).comm]
      exact (prj_zero K b _ _).2 ⟨-u1, by
        change ((l : W) ^ b) • (-u1) = K.d j g1
        rw [smul_neg]
        exact neg_eq_of_add_eq_zero_right e1.symm⟩
    refine ⟨(quo l K b).cls _ hc, (Submodule.Quotient.eq (((quo l L b).B j).submoduleOf ((quo l L b).Z j))).2 ?_⟩
    change (qred l f h).f j ((prj l K b).f j g1) - z.1 ∈ (quo l L b).B j
    have e3 : (qred l f h).f j ((prj l K b).f j g1) - z.1 = (redg l L h).f j (sdL (quo l L m) j g2) := by
      have e4 : (redg l L h).f j (((l : W) ^ b) • u2) = 0 := (redg_zero L h j _).2 ⟨u2, rfl⟩
      have e5 : (qred l f h).f j ((prj l K b).f j g1) = (redg l L h).f j (f.f j g1) := rfl
      rw [← hw, e2, map_add, e4, zero_add, map_sub, e5]
      abel
    rw [e3]
    exact redg_shD L h j g2
end GlobalTheory.CompanionTheory.QredFlat
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Ls CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LsG
set_option maxHeartbeats 1000000
theorem solution : ∀ (W : Type) [CommRing W] (l : ℕ) (K L : Cx.{1} W) (m : ℕ) (f : Cx.Hom K (quo l L m) (RingHom.id W)), FlatL l m K → FlatL l (m + 1) L → (∀ j, Function.Bijective (f.mapH j)) → ∀ b (h : b ≤ m) j, Function.Bijective ((qred l f h).mapH j) := by
  first | exact @GlobalTheory.CompanionTheory.QredFlat.qred_bij | exact GlobalTheory.CompanionTheory.QredFlat.qred_bij | (intros; apply GlobalTheory.CompanionTheory.QredFlat.qred_bij <;> assumption)
