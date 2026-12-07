-- Prove2me | solution 1 for GlobalTheory.UPel.HT.exists_tateIsoO_of_period
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T01:34:28.991067+00:00
-- url     : https://prove2.me/submissions/fc13be89-f241-4857-a985-8c40b929a994

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_fb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardAbelianVarietyTorsionSepClosed
import Definitions.hex_6f.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTateIsoOfPeriods
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_ca.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeToPTateSimilitudeComplexTorus
import Theorems.hex_b1.hex_ca.Thm_GlobalTheory_CommPairing_weilIs_pull
import Theorems.hex_56.hex_52.Thm_GlobalTheory_HTTate_one_comp_hom
import Theorems.hex_76.hex_96.Thm_GlobalTheory_HTTate_pre_injective
import Theorems.hex_7b.hex_a1.Thm_GlobalTheory_HTTate_pre_onto
import Theorems.hex_23.hex_f3.Thm_GlobalTheory_HTTate_unitOn_pull
import Theorems.hex_86.hex_8f.Thm_GlobalTheory_PeriodTate_rt_congr
import Theorems.hex_55.hex_1c.Thm_GlobalTheory_PeriodTate_rt_mul
import Theorems.hex_5b.hex_ae.Thm_GlobalTheory_PeriodTate_rt_pow
import Theorems.hex_ca.hex_9c.Thm_GlobalTheory_PeriodTate_rt_prim
import Theorems.hex_f9.hex_b2.Thm_GlobalTheory_PeriodTate_rt_val
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
open Classical
theorem solution : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (N : ℕ) (ρ : D.O →+* Matrix (Fin D.g) (Fin D.g) ℂ) (A : Over (Sp ℂ)) [GrpObj A] [IsCommMonObj A] (act : OActN D.O A) (L : LB A.left) (D' : PLat D.O D.inv) t (Q : D'.La →+ (Fin D.g → ℂ)) (e : (Fin D.g → ℂ) → (Over.mk (𝟙 (Sp ℂ)) ⟶ A)) (eta : D.La → (𝟙_ (Over (Sp ℂ)) ⟶ A)), 0 < N → N.Coprime p → IsAbelianScheme A → L.IsLB → Genus p N D.plat D' t → IsPeriod D' ρ Q → (∀ z w, e (z + w) = e z * e w) → Function.Surjective e → (∀ z, e z = 1 ↔ z ∈ Q.range) → (∀ a z, e (ρ a *ᵥ z) = e z ≫ act.act a) → (∀ (k : ℕ) (a b : D'.La) (c : ℂˣ), 0 < k → (c : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * (D'.EF a b : ℂ) / k) → Out.WeilIs A L k (e ((k : ℂ)⁻¹ • Q a)) (e ((k : ℂ)⁻¹ • Q b)) (unitOn c)) → (∀ a, toUnit _ ≫ eta a = e ((N : ℂ)⁻¹ • Q (t a))) → ∀ (k : Type) [Field k] [IsAlgClosed k] (x : Sp k ⟶ Sp ℂ), ∃ I : TateIsoO D k (Over.mk x ⟶ A) (fun c g => g ≫ act.act c) (fun n g g' z => Out.WeilIs A L n g g' (unitOn z)), ∀ y, toUnit _ ≫ eta y = I.ev N y := by
  intro p _ D N ρ A _ _ act L D' t Q e eta hN hNp hA hL hG hP hadd hsurj hker hact hW heta k _ _ x
  obtain ⟨f, ν, rfl, htow, hgen⟩ := hG
  obtain ⟨j, rfl⟩ : ∃ j : ℂ →+* k, spMap j = x := ⟨(Spec.preimage x).hom, by simp [spMap]⟩
  have hGF : Out.GlobalFnsSt := GlobalTheory.abelianSchemeLaws_all.1.globalFns
  let π := preHom (G := A) (GlobalTheory.HTTate.toC j)
  have hπ : Function.Injective π := GlobalTheory.HTTate.pre_injective j A
  let e' : Multiplicative (Fin D.g → ℂ) →* (Over.mk (𝟙 (Sp ℂ)) ⟶ A) :=
    MonoidHom.mk' (fun z => e z.toAdd) fun z w => hadd _ _
  have hpow : ∀ (n : ℕ) z, e z ^ n = e (n • z) := fun n z => (map_pow e' (Multiplicative.ofAdd z) n).symm
  have hsm : ∀ n : ℕ, 0 < n → ∀ z : Fin D.g → ℂ, n • (n : ℂ)⁻¹ • z = z := fun n hn z => by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_smul]
  have hsm' : ∀ n : ℕ, 0 < n → ∀ z : Fin D.g → ℂ, (n : ℂ)⁻¹ • n • z = z := fun n hn z => by
    rw [smul_comm, hsm n hn]
  have hshift : ∀ n : ℕ, 0 < n → ∀ a c : D'.La, e ((n : ℂ)⁻¹ • Q (a + n • c)) = e ((n : ℂ)⁻¹ • Q a) := by
    intro n hn a c
    rw [map_add, smul_add, hadd, map_nsmul, hsm' n hn, (hker _).2 ⟨c, rfl⟩, _root_.mul_one]
  let ev : ℕ → D.La → (Over.mk (spMap j) ⟶ A) := fun n a =>
    if 0 < n ∧ n.Coprime p then π (e ((n : ℂ)⁻¹ • Q (f n a))) else 1
  have hev : ∀ n, 0 < n → n.Coprime p → ∀ a, ev n a = π (e ((n : ℂ)⁻¹ • Q (f n a))) :=
    fun n hn hc a => if_pos ⟨hn, hc⟩
  have hev' : ∀ n, ¬ (0 < n ∧ n.Coprime p) → ∀ a, ev n a = 1 := fun n h a => if_neg h
  refine ⟨{ ζ := fun n => Units.map j.toMonoidHom (GlobalTheory.PeriodTate.rt n (ν n))
            ζ_prim := fun n hn hc => (GlobalTheory.PeriodTate.rt_prim hn (hgen n hn hc).1).map_of_injective
              (Units.map_injective j.injective)
            ζ_pow := fun n m hn hm hc => by
              rw [← map_pow, GlobalTheory.PeriodTate.rt_pow hm, GlobalTheory.PeriodTate.rt_congr hn (htow n m hn hm hc).1]
            ev := ev
            add := fun n a b => ?_
            lin := fun n c a => ?_
            ker := fun n hn hc a => ?_
            onto := fun n hn hc q => ?_
            tower := fun n m hn hm hc a => ?_
            isom := fun n hn hc a b => ?_ }, fun y => ?_⟩
  · by_cases h : 0 < n ∧ n.Coprime p
    · have hf : f n (a + b) = f n a + f n b := (f n).map_add a b
      rw [hev n h.1 h.2, hev n h.1 h.2, hev n h.1 h.2, hf, map_add, smul_add, hadd, map_mul]
    · rw [hev' n h, hev' n h, hev' n h, _root_.mul_one]
  · by_cases h : 0 < n ∧ n.Coprime p
    · rw [hev n h.1 h.2, hev n h.1 h.2]
      obtain ⟨d, hd⟩ := (hgen n h.1 h.2).2.1 c a
      replace hd : f n (c • a) = c • f n a + n • d := hd
      show π _ = π _ ≫ _
      rw [hd, hshift n h.1, show π (e ((n : ℂ)⁻¹ • Q (f n a))) ≫ act.act c =
        π (e ((n : ℂ)⁻¹ • Q (f n a)) ≫ act.act c) from Category.assoc _ _ _, ← hact, hP.1, Matrix.mulVec_smul]
    · rw [hev' n h, hev' n h]
      haveI := act.hom c
      exact (GlobalTheory.HTTate.one_comp_hom (act.act c)).symm
  · rw [hev n hn hc, map_eq_one_iff π hπ, hker]
    have hk : (∃ e, f n a = n • e) ↔ ∃ e : D.La, a = n • e := (hgen n hn hc).2.2.1 a
    rw [← hk]
    constructor
    · rintro ⟨c, hc'⟩
      exact ⟨c, hP.2.1 (by rw [map_nsmul, hc', hsm n hn])⟩
    · rintro ⟨c, hc'⟩
      exact ⟨c, by rw [hc', map_nsmul, hsm' n hn]⟩
  · constructor
    · intro hq
      obtain ⟨y, hy, rfl⟩ := GlobalTheory.HTTate.pre_onto j A hA hn q hq
      obtain ⟨z, rfl⟩ := hsurj y
      rw [hpow, hker] at hy
      obtain ⟨a', ha'⟩ := hy
      obtain ⟨a, c, rfl⟩ := (hgen n hn hc).2.2.2.1 a'
      refine ⟨a, (hev n hn hc a).trans (congrArg π ?_)⟩
      rw [← hshift n hn _ c, ha', hsm' n hn]
    · rintro ⟨a, rfl⟩
      rw [hev n hn hc, ← map_pow, hpow, hsm n hn, (hker _).2 ⟨_, rfl⟩, map_one]
  · have hn' : n.Coprime p := Nat.Coprime.coprime_dvd_left (Nat.dvd_mul_right n m) hc
    obtain ⟨c, hc'⟩ := (htow n m hn hm hc).2 a
    replace hc' : f (n * m) a = f n a + n • c := hc'
    rw [hev _ (Nat.mul_pos hn hm) hc, hev n hn hn', ← map_pow, hpow, Nat.cast_mul, mul_inv_rev, mul_smul,
      hsm m hm, hc', hshift n hn]
  · show Out.WeilIs A L n (ev n a) (ev n b)
      (unitOn (Units.map j.toMonoidHom (GlobalTheory.PeriodTate.rt n (ν n)) ^ (2 * D.EF a b)))
    have h := GlobalTheory.CommPairing.weilIs_pull hGF hA hL (GlobalTheory.HTTate.toC j)
      (hW n (f n a) (f n b) (GlobalTheory.PeriodTate.rt n _) hn (GlobalTheory.PeriodTate.rt_val _ _))
    have e2 : D.plat.EF a b = 2 * D.EF a b := by
      show ((2 : ℤ) • D.EF) a b = _
      rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
    have hν : (n : ℤ) ∣ D'.EF (f n a) (f n b) - ν n * (2 * D.EF a b) := by
      rw [← e2]; exact (hgen n hn hc).2.2.2.2 a b
    rw [GlobalTheory.HTTate.unitOn_pull, GlobalTheory.PeriodTate.rt_congr hn hν, GlobalTheory.PeriodTate.rt_mul, map_zpow] at h
    rw [hev n hn hc, hev n hn hc]
    exact h
  · show toUnit _ ≫ eta y = ev N y
    rw [hev N hN hNp]
    show _ = GlobalTheory.HTTate.toC j ≫ e _
    rw [← heta, ← Category.assoc]
    congr 1
