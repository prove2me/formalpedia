-- Prove2me | solution 1 for GlobalTheory.TateGlue.exists_gTateIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T23:14:50.073695+00:00
-- url     : https://prove2.me/submissions/fc067cd8-094f-4fdb-9836-f36bac5cde4d

import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_6e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordsOfGenericPoint
import Theorems.hex_ce.hex_a3.Thm_GlobalTheory_TateGlue_bezout
import Theorems.hex_d2.hex_ba.Thm_GlobalTheory_TateGlue_eq_of_pow_eq
import Theorems.hex_10.hex_e8.Thm_GlobalTheory_TateGlue_zpow_left
import Theorems.hex_85.hex_91.Thm_GlobalTheory_TateGlue_zpow_right
import Theorems.hex_16.hex_09.Thm_GlobalTheory_TateGlue_zpow_pow_comm
import Theorems.hex_75.hex_06.Thm_GlobalTheory_TateGlue_glue_mul
import Theorems.hex_7d.hex_ea.Thm_GlobalTheory_TateGlue_map_glue
import Theorems.hex_7a.hex_03.Thm_GlobalTheory_TateGlue_hom_zsmul
import Theorems.hex_94.hex_48.Thm_GlobalTheory_TateGlue_cop
import Theorems.hex_fa.hex_c6.Thm_GlobalTheory_TateGlue_sys_left
import Theorems.hex_64.hex_b0.Thm_GlobalTheory_TateGlue_sys_right
import Theorems.hex_72.hex_b7.Thm_GlobalTheory_TateGlue_sys_pow_self
import Theorems.hex_ff.hex_de.Thm_GlobalTheory_TateGlue_sys_tower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev
open GlobalTheory GlobalTheory.TateGlue
namespace GlobalTheory.TateGlue
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (k : Type) [Field k] (Q : Type) [CommGroup Q] (act : D.O → Q → Q) (E : ℕ → Q → Q → kˣ → Prop), (∀ c a b, act c (a * b) = act c a * act c b) → (∀ n, 0 < n → ∀ a b : Q, a ^ n = 1 → b ^ n = 1 → ∃ c, E n a b c) → (∀ n, 0 < n → ∀ (a b : Q) (c c' : kˣ), E n a b c → E n a b c' → c = c') → (∀ n m, 0 < n → 0 < m → ∀ (a b : Q) (c : kˣ), a ^ (n * m) = 1 → b ^ (n * m) = 1 → E (n * m) a b c → E n (a ^ m) (b ^ m) (c ^ m)) → ∀ (I : TateIsoO D k Q act E) (ζ : ℕ → kˣ) (ev : ℕ → D.La → Q), (∀ r, IsPrimitiveRoot (ζ r) (p ^ r)) → (∀ r, ζ (r + 1) ^ p = ζ r) → (∀ r, (∀ x y, ev r (x + y) = ev r x * ev r y) ∧ (∀ (c : D.O) x, ev r (c • x) = act c (ev r x)) ∧ (∀ x, ev r x = 1 ↔ ∃ y, x = (p ^ r) • y) ∧ (∀ g : Q, g ^ (p ^ r) = 1 ↔ ∃ x, ev r x = g)) → (∀ r x, ev (r + 1) x ^ p = ev r x) → (∀ r x y, E (p ^ r) (ev r x) (ev r y) (ζ r ^ (2 * D.EF x y))) → ∃ J : GTateIso D.toG k Q act E, ∀ n, 0 < n → n.Coprime p → ∀ y : D.La, J.ev n y = I.ev n y := by
  intro p hpF D k _ Q _ act E hact hex huniq hlev I ζ ev hζ hζ' hev hev' hE
  have hp : p.Prime := hpF.out
  have ζ1 : ∀ r, ζ r ^ (p ^ r) = 1 := fun r => (hζ r).pow_eq_one
  have ζ2 : ∀ n, 0 < n → n.Coprime p → I.ζ n ^ n = 1 := fun n hn hc => (I.ζ_prim n hn hc).pow_eq_one
  have e1 : ∀ (y : D.La) r, ev r y ^ (p ^ r) = 1 := fun y r => ((hev r).2.2.2 _).2 ⟨y, rfl⟩
  have e2 : ∀ (y : D.La) n, 0 < n → n.Coprime p → I.ev n y ^ n = 1 := fun y n hn hc =>
    (I.onto n hn hc _).2 ⟨y, rfl⟩
  let Z : ℕ → kˣ := sys p ζ I.ζ
  let V : ℕ → D.La → Q := fun n y => sys p (fun r => ev r y) (fun n => I.ev n y) n
  have Zl : ∀ n, 0 < n → Z n ^ (n / p ^ n.factorization p) = ζ (n.factorization p) := fun n hn =>
    sys_left hp ζ1 ζ2 hn
  have Zr : ∀ n, 0 < n → Z n ^ (p ^ n.factorization p) = I.ζ (n / p ^ n.factorization p) := fun n hn =>
    sys_right hp ζ1 ζ2 hn
  have Vl : ∀ n, 0 < n → ∀ y, V n y ^ (n / p ^ n.factorization p) = ev (n.factorization p) y := fun n hn y =>
    sys_left hp (e1 y) (e2 y) hn
  have Vr : ∀ n, 0 < n → ∀ y, V n y ^ (p ^ n.factorization p) = I.ev (n / p ^ n.factorization p) y :=
    fun n hn y => sys_right hp (e1 y) (e2 y) hn
  have V1 : ∀ n, 0 < n → ∀ y, V n y ^ n = 1 := fun n hn y => sys_pow_self hp (e1 y) (e2 y) hn
  have hker : ∀ n, 0 < n → ∀ x : D.La, V n x = 1 ↔ ∃ y, x = n • y := by
    intro n hn x
    have hl := Vl n hn x
    have hr := Vr n hn x
    have hc := cop hp hn
    have hN := Nat.ordCompl_pos p hn.ne'
    have hNp := (Nat.coprime_ordCompl hp hn.ne').symm
    have hn' := Nat.ordProj_mul_ordCompl_eq_self n p
    have k1 := (hev (n.factorization p)).2.2.1 x
    have k2 := I.ker _ hN hNp x
    generalize V n x = q at *
    generalize n / p ^ n.factorization p = N at *
    generalize ev (n.factorization p) x = a at *
    generalize p ^ n.factorization p = P at *
    constructor
    · rintro rfl
      obtain ⟨y1, h1⟩ := k1.1 (by rw [← hl, one_pow])
      obtain ⟨y2, h2⟩ := k2.1 (by rw [← hr, one_pow])
      refine ⟨N.gcdA P • y1 + N.gcdB P • y2, ?_⟩
      have hx : x = ((N : ℤ) * N.gcdA P) • x + ((P : ℤ) * N.gcdB P) • x := by
        rw [← add_smul, bezout hc, one_smul]
      rw [hx, ← hn']
      nth_rewrite 1 [h1]
      rw [h2]
      simp only [← natCast_zsmul, smul_add, smul_smul]
      congr 2 <;> push_cast <;> ring
    · rintro ⟨y, hy⟩
      refine eq_of_pow_eq hc ?_ ?_
      · rw [hl, one_pow]; exact k1.2 ⟨N • y, by rw [hy, ← hn', mul_smul]⟩
      · rw [hr, one_pow]; exact k2.2 ⟨P • y, by rw [hy, ← hn', mul_comm, mul_smul]⟩
  have honto : ∀ n, 0 < n → ∀ q : Q, q ^ n = 1 ↔ ∃ x, V n x = q := by
    intro n hn q
    refine ⟨fun hq => ?_, fun ⟨x, hx⟩ => hx ▸ V1 n hn x⟩
    have hl := Vl n hn
    have hr := Vr n hn
    have hc := cop hp hn
    have hN := Nat.ordCompl_pos p hn.ne'
    have hNp := (Nat.coprime_ordCompl hp hn.ne').symm
    have hn' := Nat.ordProj_mul_ordCompl_eq_self n p
    have a1 := (hev (n.factorization p)).1
    have o1 := (hev (n.factorization p)).2.2.2
    have a2 := I.add (n / p ^ n.factorization p)
    have o2 := I.onto _ hN hNp
    generalize n / p ^ n.factorization p = N at *
    generalize ev (n.factorization p) = f at *
    generalize p ^ n.factorization p = P at *
    obtain ⟨x1, h1⟩ := (o1 (q ^ N)).1 (by rw [← pow_mul, mul_comm, hn', hq])
    obtain ⟨x2, h2⟩ := (o2 (q ^ P)).1 (by rw [← pow_mul, hn', hq])
    refine ⟨((N : ℤ) * N.gcdA P) • x1 + ((P : ℤ) * N.gcdB P) • x2, eq_of_pow_eq hc ?_ ?_⟩
    · rw [hl, a1, hom_zsmul f a1, hom_zsmul f a1, zpow_left hc ((o1 _).2 ⟨x1, rfl⟩), zpow_mul, zpow_natCast,
        (o1 _).2 ⟨x2, rfl⟩, one_zpow, _root_.mul_one, h1]
    · rw [hr, a2, hom_zsmul _ a2, hom_zsmul _ a2, zpow_right hc ((o2 _).2 ⟨x2, rfl⟩), zpow_mul, zpow_natCast,
        (o2 _).2 ⟨x1, rfl⟩, one_zpow, _root_.one_mul, h2]
  have hisom : ∀ n, 0 < n → ∀ x y : D.La, E n (V n x) (V n y) (Z n ^ (2 * D.EF x y)) := by
    intro n hn x y
    obtain ⟨c, hc0⟩ := hex n hn _ _ (V1 n hn x) (V1 n hn y)
    have hc := cop hp hn
    have hN := Nat.ordCompl_pos p hn.ne'
    have hP : 0 < p ^ n.factorization p := pow_pos hp.pos _
    have hNp := (Nat.coprime_ordCompl hp hn.ne').symm
    have hn' := Nat.ordProj_mul_ordCompl_eq_self n p
    have hn'' := (mul_comm _ _).trans hn'
    have l1 := hlev _ _ hP hN (V n x) (V n y) c (by rw [hn']; exact V1 n hn x) (by rw [hn']; exact V1 n hn y)
      (by rw [hn']; exact hc0)
    have l2 := hlev _ _ hN hP (V n x) (V n y) c (by rw [hn'']; exact V1 n hn x) (by rw [hn'']; exact V1 n hn y)
      (by rw [hn'']; exact hc0)
    rw [Vl n hn, Vl n hn] at l1
    rw [Vr n hn, Vr n hn] at l2
    have c1 := huniq _ hP _ _ _ _ l1 (hE _ x y)
    have c2 := huniq _ hN _ _ _ _ l2 (I.isom _ hN hNp x y)
    have : c = Z n ^ (2 * D.EF x y) := by
      refine eq_of_pow_eq hc ?_ ?_
      · rw [c1, zpow_pow_comm, Zl n hn]
      · rw [c2, zpow_pow_comm, Zr n hn]
    exact this ▸ hc0
  refine ⟨{ ζ := Z
            ζ_prim := fun n hn => ⟨sys_pow_self hp ζ1 ζ2 hn, fun l hl => ?_⟩
            ζ_pow := fun n m hn hm => sys_tower hp ζ1 ζ2 hζ' I.ζ_pow hn hm
            ev := V
            add := fun n (x y : D.La) => ?_
            lin := fun n (b : D.O) (x : D.La) => ?_
            ker := hker
            onto := honto
            tower := fun n m hn hm x => sys_tower hp (e1 x) (e2 x) (fun r => hev' r x)
              (fun n m hn hm hc => I.tower n m hn hm hc x) hn hm
            isom := hisom }, fun n hn hc y => ?_⟩
  · have hN := Nat.ordCompl_pos p hn.ne'
    have hNp := (Nat.coprime_ordCompl hp hn.ne').symm
    have d1 := (hζ (n.factorization p)).dvd_of_pow_eq_one l (by
      rw [← Zl n hn, ← pow_mul, mul_comm, pow_mul, hl, one_pow])
    have d2 := (I.ζ_prim _ hN hNp).dvd_of_pow_eq_one l (by
      rw [← Zr n hn, ← pow_mul, mul_comm, pow_mul, hl, one_pow])
    have := (cop hp hn).symm.mul_dvd_of_dvd_of_dvd d1 d2
    rwa [Nat.ordProj_mul_ordCompl_eq_self] at this
  · change glue _ _ (ev _ (x + y)) (I.ev _ (x + y)) = glue _ _ (ev _ x) (I.ev _ x) * glue _ _ (ev _ y) (I.ev _ y)
    rw [(hev _).1, I.add, glue_mul]
  · change glue _ _ (ev _ (b • x)) (I.ev _ (b • x)) = act b (glue _ _ (ev _ x) (I.ev _ x))
    rw [(hev _).2.1, I.lin, map_glue _ _ (act b) (hact b)]
  · have h0 : n.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd ((Nat.Prime.coprime_iff_not_dvd hp).1 hc.symm)
    have := Vr n hn y
    rw [h0, pow_zero, pow_one, Nat.div_one] at this
    exact this
end GlobalTheory.TateGlue
