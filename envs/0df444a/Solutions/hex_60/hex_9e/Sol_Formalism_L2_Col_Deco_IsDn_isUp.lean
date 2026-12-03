-- Prove2me | solution 1 for Formalism.L2.Col.Deco.IsDn.isUp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T07:06:44.091073+00:00
-- url     : https://prove2.me/submissions/01e9fe8b-4925-40bd-af62-73211e54cfa8

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_99.hex_d0.Thm_Formalism_L2_Col_unimodular_eq_of_le
import Theorems.hex_c2.hex_ce.Thm_Formalism_L2_Col_Deco_up_f_of_mem
import Theorems.hex_a3.hex_e5.Thm_Formalism_L2_Col_Deco_up_f_ne
import Theorems.hex_2e.hex_66.Thm_Formalism_L2_Col_Deco_Ok_smul_mem_kerAt
import Theorems.hex_99.hex_5a.Thm_Formalism_L2_Col_Deco_Ok_conj_smul_dnN_mem
import Theorems.hex_e3.hex_e6.Thm_Formalism_HermitianLatticesTheory_neighbourConstruct_mem_inv
import Theorems.hex_6e.hex_1c.Thm_Formalism_HermitianLatticesTheory_neighbourConstruct_mem_span
import Theorems.hex_63.hex_86.Thm_Formalism_L2_Col_Deco_Ok_ext_on
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace Deco.IsDn
theorem _root_.solution {d d' : Deco E n ST SG} (hd : d.Ok) (hd' : d'.Ok) {P : ST}
    (hP : MoveHyp ST SG P) {q : 𝓞 E} (hq : q ∈ P.1.asIdeal) (hq2 : q ∉ P.1.asIdeal ^ 2)
    (h : Deco.IsDn P q d' d) : Deco.IsUp P q d d' := by
  classical
  obtain ⟨h1, h2⟩ := h
  have hN : d.N = d'.dnN P := congrArg Deco.N h1
  have hf : ∀ Q : ST, Q ≠ P → d.f Q = d'.f Q := fun Q hQ =>
    (congrFun (congrArg Deco.f h1) Q).trans (Function.update_of_ne hQ _ _)
  have hbe : d.be = d'.be := by
    have := congrArg Deco.be h1
    exact this
  have hBN : d'.kerAt P ≤ d.N := by
    rw [hN]; exact le_sup_left

  obtain ⟨e0, he0, hne⟩ := hd'.f_ne P
  have := P.1.isMaximal
  obtain ⟨b, hb⟩ := Ideal.Quotient.exists_inv hne
  obtain ⟨t0, rfl⟩ := Ideal.Quotient.mk_surjective b
  set e := t0 • e0 with hedef
  have he : e ∈ d'.N := Submodule.smul_mem _ t0 he0
  have hfe : d'.f P e = 1 := by
    rw [hd'.f_smul P t0 e0 (le_locP _ _ he0), mul_comm, hb]
  have hx : q • e ∈ d.N := hBN (hd'.smul_mem_kerAt P hq he)
  have hfx : d.f P (q • e) = 1 := h2 e he hfe
  have hup := hd.up P hP hq hq2 hx hfx
  obtain ⟨-, huni, -, h4, h5⟩ := upN_spec hd.lat hd.uni P.1 hP.ne hx

  have hdec : ∀ y ∈ d'.N, ∃ c : 𝓞 E, Ideal.Quotient.mk P.1.asIdeal c = d'.f P y ∧
      y - c • e ∈ d'.kerAt P := by
    intro y hy
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (d'.f P y)
    refine ⟨c, hc, ?_⟩
    rw [hd'.mem_kerAt]
    refine ⟨Submodule.sub_mem _ hy (Submodule.smul_mem _ c he), ?_⟩
    have e1 : y - c • e = y + (-c) • e := by rw [neg_smul, sub_eq_add_neg]
    rw [e1, hd'.f_add P y (le_locP _ _ hy) _ (le_locP _ _ (Submodule.smul_mem _ _ he)),
      hd'.f_smul P (-c) e (le_locP _ _ he), hfe, mul_one, map_neg, hc, add_neg_cancel]
  have heA : e ∈ upA P.1.asIdeal d.N (q • e) := by
    obtain ⟨a, ha, r, hr, har⟩ := exists_inv_unif P.1 hq hq2
    obtain ⟨t, p, hp, etp⟩ := P.1.isMaximal.exists_inv hr
    have e1 : e = p • e + (t • a) • (q • e) := by
      have : (t • a) • (q • e) = (t * r) • e := by
        rw [← algebraMap_smul E q e, smul_smul, smul_mul_assoc, mul_comm a, har, ← algebraMap_smul E t,
          smul_eq_mul, ← map_mul, algebraMap_smul]
      rw [this, ← add_smul, add_comm, etp, one_smul]
    have h3 : p • e + (t • a) • (q • e) ∈ upA P.1.asIdeal d.N (q • e) :=
      Submodule.add_mem_sup (hBN (hd'.smul_mem_kerAt P hp he))
        (Submodule.subset_span ⟨t • a, Submodule.smul_mem _ t ha, rfl⟩)
    rwa [← e1] at h3
  have hN'A : d'.N ≤ upA P.1.asIdeal d.N (q • e) := by
    intro y hy
    obtain ⟨c, -, hc⟩ := hdec y hy
    have : y = (y - c • e) + c • e := by abel
    rw [this]
    exact Submodule.add_mem _ ((le_sup_left : d.N ≤ upA P.1.asIdeal d.N (q • e)) (hBN hc))
      (Submodule.smul_mem _ c heA)
  have hNeq : upN P.1.asIdeal d.N (q • e) = d'.N := by
    refine unimodular_eq_of_le huni hd'.uni (sup_le ?_ ?_)
    · have := dual_anti hN'A
      rwa [show dual (hStd E n) d'.N = d'.N from hd'.uni] at this
    · rw [conjIdeal_asIdeal, Submodule.smul_le]
      intro r hr z hz
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hz
      obtain ⟨b, hb, rfl⟩ := neighbourConstruct_mem_span.1 hv
      obtain ⟨β, hβ⟩ := neighbourConstruct_mem_inv.1 hb q hq
      have e1 : b • (q • e) = β • e := by
        rw [← algebraMap_smul E q e, smul_smul, mul_comm, ← hβ, algebraMap_smul]
      rw [smul_add, e1]
      rw [hN] at hu
      exact Submodule.add_mem _ ((hd'.mem_kerAt P _).1 (hd'.conj_smul_dnN_mem P hr hu)).1
        (Submodule.smul_mem _ r (Submodule.smul_mem _ β he))
  refine ⟨q • e, hx, hfx, ?_⟩
  refine Deco.Ok.ext_on hd' hup hNeq.symm (fun Q y hy => ?_) (fun w y _ => ?_)
  · by_cases hQ : Q = P
    · subst hQ
      rw [d.up_f_of_mem Q q _ (hNeq.symm ▸ hy)]
      obtain ⟨c, hc1, hc2⟩ := hdec y hy
      have e1 : q • y = q • (y - c • e) + c • (q • e) := by
        rw [smul_comm c q e, ← smul_add]
        congr 1
        abel
      rw [e1, hd.f_add Q _ (le_locP _ _ (d.N.smul_mem q (hBN hc2))) _
        (le_locP _ _ (d.N.smul_mem c hx)), hd.f_smul Q q _ (le_locP _ _ (hBN hc2)),
        hd.f_smul Q c _ (le_locP _ _ hx), hfx, Ideal.Quotient.eq_zero_iff_mem.2 hq, zero_mul,
        zero_add, mul_one, hc1]
    · rw [d.up_f_ne P q _ hQ, hf Q hQ]
  · change d'.be w y = d.be w y
    rw [hbe]
end Deco.IsDn
end Formalism.L2.Col
