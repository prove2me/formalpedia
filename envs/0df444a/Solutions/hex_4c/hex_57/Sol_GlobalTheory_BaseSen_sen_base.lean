-- Prove2me | solution 1 for GlobalTheory.BaseSen.sen_base
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:06:29.549483+00:00
-- url     : https://prove2.me/submissions/103d284c-b569-40ba-8d7a-867b9cd4befc

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b6.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsPresOfRealD
import Definitions.hex_5a.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatticeMembershipByPowerSeries
import Definitions.hex_67.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GmultTransport
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow
import Definitions.hex_1d.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachDeltaInvariantsReductionIsLatticeStatement
import Definitions.hex_41.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReductionStatement
import Definitions.hex_14.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenMultisetBaseLatticeEqJumpsMod
import Theorems.hex_1a.hex_f7.Thm_GlobalTheory_BaseSen_exists_isC
import Theorems.hex_c2.hex_52.Thm_GlobalTheory_BaseSen_map_prod_c
import Theorems.hex_af.hex_49.Thm_GlobalTheory_BaseSen_rank_eq
import Theorems.hex_66.hex_c8.Thm_GlobalTheory_BaseSen_sen_gen
import Theorems.hex_ca.hex_e7.Thm_GlobalTheory_T_map_gamma_eq_deltaPi_teichmuller
import Theorems.hex_34.hex_d4.Thm_GlobalTheory_T_wachDeltaInvariants_reduction_isLattice
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1600000


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.BaseSen
set_option maxHeartbeats 1600000
theorem solution : ∀ {l : ℕ} [Fact l.Prime] {P : LocPrime l} (H : LocHW l P) (S : TopSit P) (k : Type) [Field k] [Algebra S.O k] [CharP k l], S.IsRes k → ∀ {R : RingPG k l} (ι : k⸨X⸩ →ₐ[k] k⸨X⸩) (F : DFun R S.n S.G) (τ : ZMod S.n → ZMod (Module.finrank ℚ_[l] ↥(K0 S.K))) (γ : (S.W H).Gam) (p : Pres (S.W H) F ι τ γ), GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters.IsCyclotomic R ι → (∀ i, (S.W H).emb (τ i) = S.emb i) → ((S.W H).χΓ γ : S.O) = 1 + (l : S.O) → GlobalTheory.WachUse.QN (S.W H) → ∀ (T : LocLat S.G ℚ_[l] ↥S.LL.1 S.O) (A : Ob k S.G) q (U : ZMod S.n → Multiset ℤ), Onto T A q → KerIs S.Γ.lam q → CrysWith (P.PD S.K) S.emb T.ρ U → ∀ N : Lats k S.n A.m, (∀ i y, y ∈ N i ↔ ∃ x : ↥(DΔ (S.W H) T), (x : (S.W H).DD T) ∈ (S.W H).N T ∧ p.j T A q i x = y) → ∀ i x, sen ((F.D A).γ i) (N i) x = resCount (U i) 0 x := by
  intro l _ P H S k _ _ _ hk R ι F τ γ p hι hτ hγ hQ T A q U hO hK hU N hN i x
  obtain ⟨N', hN', hL⟩ := GlobalTheory.T.wachDeltaInvariants_reduction_isLattice H S k hk ι F τ γ p hι hτ hγ hQ T A q U hO hK hU
  have hNN : N' i = N i := by ext y; rw [hN, hN']
  obtain ⟨-, e, he⟩ := GlobalTheory.T.map_gamma_eq_deltaPi_teichmuller H S k
  have hpl : (P.PD S.K).p = l := P.PD_p S.K
  have hp : (((P.PD S.K).p : ℕ) : k) = 0 := by rw [hpl]; exact CharP.cast_eq_zero k l
  have hτb : Function.Bijective τ := by
    have h1 : (S.W H).emb ∘ τ = S.emb := funext hτ
    exact (Function.Bijective.of_comp_iff' (S.W H).emb_bij τ).1 (h1 ▸ S.hyp.1.2.2.2.1)
  let t := Equiv.ofBijective τ hτb
  have hU' : CrysWith (P.PD S.K) (S.W H).emb T.ρ fun j => U (t.symm j) := by
    refine ⟨hU.1, fun j => ?_⟩
    obtain ⟨j, rfl⟩ := t.surjective j
    change HasJumps _ _ ((S.W H).emb (τ j)) (U (t.symm (t j)))
    rw [hτ, t.symm_apply_apply]
    exact hU.2 j
  have hγ' : ((S.W H).χΓ γ : S.O) = 1 + (((P.PD S.K).p : ℕ) : S.O) := by rw [hpl]; exact hγ
  obtain ⟨c, hc, hc2⟩ := exists_isC (LL := ↥S.LL.1) hp _ hγ'
  obtain ⟨ν, hν, -, hν'⟩ := hQ.2.2.2.2.2 T _ hU' γ hγ' c hc
  obtain ⟨b, hb1, hb2, hb3⟩ := hQ.1 T hU.1
  obtain ⟨M, hM1, hM2⟩ := hν' _ (fun j => ⟨b j, hb1 j⟩) hb2 hb3 (τ i)
  haveI := T.L.free
  haveI : Module.Finite S.O ↥T.L.T := Module.Finite.iff_fg.2 T.L.fg
  have hm := rank_eq S.Γ.lam hk.1 ((hk.2 _).2 dvd_rfl) q hK
  rw [sen_gen p hp (fun a ha => (hι.2.2.1 _).1 fun z hz => ?_) hO hm (fun j => ⟨b j, hb1 j⟩) hb2 hb3 ν hν i (N i)
    (hN i) (hNN ▸ hL i) M hM2 x, hM1, map_prod_c c hc2]
  · have : t.symm (τ i) = i := t.symm_apply_apply i
    exact congrArg (fun j => resCount (U j) 0 x) this
  · obtain ⟨δ, hδ⟩ := e.surjective ⟨z, hz⟩
    have h1 := he δ a
    rw [hδ, ha δ.1 δ.2] at h1
    exact h1.symm
