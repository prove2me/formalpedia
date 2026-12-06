-- Prove2me | solution 1 for GlobalTheory.T.senMultiset_base_lattice_eq_jumps_mod
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:12:58.569282+00:00
-- url     : https://prove2.me/submissions/64fbedfd-3433-4c92-86d0-5bd65155f2ab

import Mathlib
import Definitions.hex_14.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenMultisetBaseLatticeEqJumpsMod
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_24.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenMultisetBaseLatticeEqJumpsModStatement
import Definitions.hex_b6.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsPresOfRealD
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Theorems.hex_ab.hex_89.Thm_GlobalTheory_BaseSen_X_smul_eq
import Theorems.hex_2c.hex_93.Thm_GlobalTheory_BaseSen_coord_inv
import Theorems.hex_1a.hex_f7.Thm_GlobalTheory_BaseSen_exists_isC
import Theorems.hex_c2.hex_52.Thm_GlobalTheory_BaseSen_map_prod_c
import Theorems.hex_af.hex_49.Thm_GlobalTheory_BaseSen_rank_eq
import Theorems.hex_dd.hex_d2.Thm_GlobalTheory_BaseSen_sen_eq_rootMultiplicity
import Theorems.hex_10.hex_66.Thm_GlobalTheory_BaseSen_smul_mem
import Theorems.hex_43.hex_de.Thm_GlobalTheory_PhiGam_Window_nab_mem_sh
import Theorems.hex_76.hex_18.Thm_GlobalTheory_PhiGam_condC_iff_nab_mem
import Theorems.hex_b9.hex_51.Thm_GlobalTheory_PhiGam_mem_sh_iff_exists
import Theorems.hex_3d.hex_ac.Thm_GlobalTheory_PhiGam_nab_apply_eq
import Theorems.hex_da.hex_a2.Thm_GlobalTheory_PhiGam_vv_ne_zero
import Theorems.hex_ca.hex_e7.Thm_GlobalTheory_T_map_gamma_eq_deltaPi_teichmuller
import Theorems.hex_34.hex_d4.Thm_GlobalTheory_T_wachDeltaInvariants_reduction_isLattice
import Theorems.hex_6b.hex_63.Thm_P2M_GlobalTheory_BaseSen_______d1fda7ecf4f0
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
namespace GlobalTheory.BaseSen
section Gen
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n₀ : ℕ}
    (W : LocWach PD LL O v n₀) {k : Type} [Field k] [Algebra O k]
variable {W} {l n : ℕ} {R : RingPG k l} {F : DFun R n G} {ι : k⸨X⸩ →ₐ[k] k⸨X⸩} {τ : ZMod n → ZMod n₀} {γ : W.Gam}
theorem sen_gen [IsDomain O] (p : Pres W F ι τ γ) (hp : ((PD.p : ℕ) : k) = 0)
    (hinv : ∀ a : O⟦X⟧, (∀ δ ∈ W.DelF, W.γ₀ δ a = a) →
      ∃ c : k⟦X⟧, ι (c : k⸨X⸩) = ((PowerSeries.map (algebraMap O k) a : k⟦X⟧) : k⸨X⸩))
    {T : LocLat G Qp LL O} {A : Ob k G} {q} (hO : Onto T A q) {m : ℕ} (hm : m ≤ A.m) (b : Fin m → ↥(W.NΔ T))
    (hli : LinearIndependent (LetA O n₀) fun j => (b j : W.DD T))
    (hsp : W.N T = Submodule.span (LetA O n₀) (Set.range fun j => (b j : W.DD T)))
    (ν : Module.End O ↥(W.NΔ T))
    (hν : ∀ y : ↥(W.NΔ T), W.γD T γ y - y = W.π₀ • ((ν y : ↥(W.NΔ T)) : W.DD T)) (i : ZMod n)
    (N : Submodule k⟦X⟧ (Vc k A.m))
    (hN : ∀ y, y ∈ N ↔ ∃ x : ↥(DΔ W T), (x : W.DD T) ∈ W.N T ∧ p.j T A q i x = y) (hL : IsLat N)
    (M : Matrix (Fin m) (Fin m) O)
    (hM : ∀ j, ∃ z ∈ W.N T, (letE (τ i) : LetA O n₀) • (((ν (b j) - ∑ j', M j' j • b j' : ↥(W.NΔ T))) : W.DD T) =
      (W.π₀ + (PD.p : LetA O n₀)) • z) (x : k) :
    sen ((F.D A).γ i) N x = (M.charpoly.map (algebraMap O k)).rootMultiplicity x := by
  let inc : ↥(W.NΔ T) →+ ↥(DΔ W T) :=
    { toFun := fun y => ⟨y.1, y.2.2⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let J : ↥(W.NΔ T) →+ Vc k A.m := (p.j T A q i).comp inc
  have hJ : ∀ y, J y = p.j T A q i ⟨y.1, y.2.2⟩ := fun _ => rfl
  have hJN : ∀ y, J y ∈ N := fun y => (hN _).2 ⟨_, y.2.1, rfl⟩
  have hsur : ∀ y ∈ N, ∃ x, J x = y := fun y hy => by
    obtain ⟨x, h1, h2⟩ := (hN y).1 hy
    exact ⟨⟨x.1, h1, x.2⟩, h2⟩
  have hs : ∀ (a : LetA O n₀) (c : k⟦X⟧) (x y : ↥(W.NΔ T)),
      ι (c : k⸨X⸩) = ((PowerSeries.map (algebraMap O k) (a (τ i)) : k⟦X⟧) : k⸨X⸩) →
      (y : W.DD T) = a • (x : W.DD T) → J y = c • J x := fun a c x y h1 h2 =>
    p.j_smul T A q hO i a c (inc x) (inc y) h1 h2
  have hιX : ι ((PowerSeries.X : k⟦X⟧) : k⸨X⸩) = ((PowerSeries.map (algebraMap O k) W.π₀₁ : k⟦X⟧) : k⸨X⸩) := by
    rw [← vv_eq_coe_X, p.ι_v]
  have hO' : ∀ (c : O) y, J (c • y) = algebraMap O k c • J y := by
    intro c y
    rw [hs (algebraMap O _ c) (PowerSeries.C (algebraMap O k c)) y (c • y) ?_ (algebraMap_smul _ c _).symm]
    · exact algebraMap_smul k⟦X⟧ _ _
    · have : (algebraMap O (LetA O n₀) c) (τ i) = PowerSeries.C c := rfl
      rw [this, PowerSeries.map_C]
      exact ι.commutes _
  have hnab : ∀ y, nab ((F.D A).γ i) (J y) = J (ν y) := by
    intro y
    have h0 : W.γD T γ y ∈ W.NΔ T := ⟨W.N_Γ T γ _ y.2.1, γ_mem W T γ (inc y)⟩
    have h1 : J ⟨_, h0⟩ = (F.D A).γ i (J y) := p.j_γ T A q hO i (inc y) (inc ⟨_, h0⟩) rfl
    have h2 := hs W.π₀ PowerSeries.X (ν y) (⟨_, h0⟩ - y) hιX (hν y)
    rw [nab_apply_eq, ← h1, ← map_sub, h2, X_smul_eq, zpow_one, inv_smul_smul₀ (vv_ne_zero k)]
  have hcoord : ∀ z ∈ W.N T, ∃ a : Fin m → LetA O n₀, ∑ j, a j • (b j : W.DD T) = z := fun z hz => by
    rw [hsp] at hz
    exact (Submodule.mem_span_range_iff_exists_fun _).1 hz
  have hspan : N = Submodule.span k⟦X⟧ (Set.range fun j => J (b j)) := by
    refine le_antisymm (fun y hy => ?_) (Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hJN _))
    obtain ⟨x, rfl⟩ := hsur y hy
    obtain ⟨a, ha⟩ := hcoord x x.2.1
    have hai := coord_inv W T _ (fun j => (b j).2.2) hli a (by rw [ha]; exact x.2.2)
    have hx : x = ∑ j, (⟨a j • (b j : W.DD T), (W.N T).smul_mem _ (b j).2.1,
        smul_mem W T (hai j) (b j).2.2⟩ : ↥(W.NΔ T)) := Subtype.ext (by rw [← ha]; simp)
    rw [hx, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    obtain ⟨c, hc⟩ := hinv (a j (τ i)) fun δ hδ => congrFun (hai j δ hδ) (τ i)
    rw [hs (a j) c (b j) _ hc rfl]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have htop : ⊤ ≤ Submodule.span k⸨X⸩ (Set.range fun j => J (b j)) := by
    rw [← hL.2, hspan, Submodule.span_span_of_tower]
  have hli' : LinearIndependent k⸨X⸩ fun j => J (b j) := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank htop ?_
    have := finrank_le_of_span_eq_top (top_le_iff.1 htop)
    simp only [Module.finrank_fin_fun, Fintype.card_fin] at this ⊢
    omega
  have hC : ∀ y ∈ N, nab ((F.D A).γ i) y ∈ N := fun y hy => by
    obtain ⟨x, rfl⟩ := hsur y hy
    rw [hnab]; exact hJN _
  have hq : PowerSeries.map (algebraMap O k) (W.π₀₁ + (PD.p : O⟦X⟧)) = PowerSeries.map (algebraMap O k) W.π₀₁ := by
    rw [map_add, map_natCast, ← map_natCast (PowerSeries.C (R := k)), hp, map_zero, add_zero]
  have hq0 : W.π₀₁ + (PD.p : O⟦X⟧) ≠ 0 := by
    intro h
    rw [h, map_zero] at hq
    have h1 := p.ι_v
    rw [← hq, map_zero, map_eq_zero] at h1
    exact vv_ne_zero k h1
  have hqi : ∀ δ ∈ W.DelF, W.γA δ (W.π₀ + (PD.p : LetA O n₀)) = W.π₀ + (PD.p : LetA O n₀) := fun δ hδ => by
    rw [map_add, map_natCast]
    congr 1
    exact funext fun _ => γ₀_π₀ W hδ
  have hei : ∀ δ ∈ W.DelF, W.γA δ (letE (τ i) : LetA O n₀) = letE (τ i) := fun δ _ => by
    funext t
    change W.γ₀ δ (letE (τ i) t) = _
    by_cases h : t = τ i
    · subst h; simp [letE]
    · simp [letE, h]
  rw [← Matrix.charpoly_map]
  refine sen_eq_rootMultiplicity _ (fun j => J (b j)) (hli'.restrict_scalars' k⟦X⟧) N hspan hC
    (fun y hy => Window.nab_mem_sh R ((F.D A).γ_semi i) ((condC_iff_nab_mem _ _).2 hC) 1 hy) _ (fun j => ?_) x
  obtain ⟨z, hz, hzz⟩ := hM j
  set w := ν (b j) - ∑ j', M j' j • b j' with hw
  have hwi : (letE (τ i) : LetA O n₀) • (w : W.DD T) ∈ W.NΔ T :=
    ⟨(W.N T).smul_mem _ w.2.1, smul_mem W T hei w.2.2⟩
  obtain ⟨a, rfl⟩ := hcoord z hz
  have hai := coord_inv W T _ (fun j => (b j).2.2) hli (fun j => (W.π₀ + (PD.p : LetA O n₀)) * a j) (by
    simp only [mul_smul, ← Finset.smul_sum, ← hzz]; exact hwi.2)
  have hzi : ∑ j, a j • (b j : W.DD T) ∈ W.NΔ T := by
    refine ⟨hz, (DΔ W T).sum_mem fun j _ => smul_mem W T (fun δ hδ => ?_) (b j).2.2⟩
    have h1 := hai j δ hδ
    rw [map_mul, hqi δ hδ] at h1
    funext t
    exact mul_left_cancel₀ hq0 (congrFun h1 t)
  have h1 : J ⟨_, hwi⟩ = (1 : k⟦X⟧) • J w := hs (letE (τ i)) 1 w _ (by simp [letE]) rfl
  have h2 : J ⟨_, hwi⟩ = (PowerSeries.X : k⟦X⟧) • J ⟨_, hzi⟩ :=
    hs (W.π₀ + (PD.p : LetA O n₀)) PowerSeries.X _ _ (by rw [hιX, ← hq]; rfl) hzz
  refine mem_sh_iff_exists.2 ⟨_, hJN ⟨_, hzi⟩, ?_⟩
  rw [← X_smul_eq, ← h2, h1, one_smul, hw, map_sub, map_sum, hnab]
  simp only [hO', Matrix.map_apply]
end Gen
end GlobalTheory.BaseSen
end
end
section
noncomputable section
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
namespace GlobalTheory.BaseSen
set_option maxHeartbeats 1600000
theorem sen_base : ∀ {l : ℕ} [Fact l.Prime] {P : LocPrime l} (H : LocHW l P) (S : TopSit P) (k : Type) [Field k] [Algebra S.O k] [CharP k l], S.IsRes k → ∀ {R : RingPG k l} (ι : k⸨X⸩ →ₐ[k] k⸨X⸩) (F : DFun R S.n S.G) (τ : ZMod S.n → ZMod (Module.finrank ℚ_[l] ↥(K0 S.K))) (γ : (S.W H).Gam) (p : Pres (S.W H) F ι τ γ), GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters.IsCyclotomic R ι → (∀ i, (S.W H).emb (τ i) = S.emb i) → ((S.W H).χΓ γ : S.O) = 1 + (l : S.O) → GlobalTheory.WachUse.QN (S.W H) → ∀ (T : LocLat S.G ℚ_[l] ↥S.LL.1 S.O) (A : Ob k S.G) q (U : ZMod S.n → Multiset ℤ), Onto T A q → KerIs S.Γ.lam q → CrysWith (P.PD S.K) S.emb T.ρ U → ∀ N : Lats k S.n A.m, (∀ i y, y ∈ N i ↔ ∃ x : ↥(DΔ (S.W H) T), (x : (S.W H).DD T) ∈ (S.W H).N T ∧ p.j T A q i x = y) → ∀ i x, sen ((F.D A).γ i) (N i) x = resCount (U i) 0 x := by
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
end GlobalTheory.BaseSen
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
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
set_option maxHeartbeats 1000000
theorem solution : ∀ {l : ℕ} [Fact l.Prime] {P : LocPrime l} (H : LocHW l P) (S : TopSit P) (k : Type) [Field k] [Algebra S.O k] [CharP k l], S.IsRes k → ∀ {R : RingPG k l} (ι : k⸨X⸩ →ₐ[k] k⸨X⸩) (F : DFun R S.n S.G) (τ : ZMod S.n → ZMod (Module.finrank ℚ_[l] ↥(K0 S.K))) (γ : (S.W H).Gam) (p : Pres (S.W H) F ι τ γ), GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters.IsCyclotomic R ι → (∀ i, (S.W H).emb (τ i) = S.emb i) → ((S.W H).χΓ γ : S.O) = 1 + (l : S.O) → GlobalTheory.WachUse.QN (S.W H) → ∀ (T : LocLat S.G ℚ_[l] ↥S.LL.1 S.O) (A : Ob k S.G) q (U : ZMod S.n → Multiset ℤ), Onto T A q → KerIs S.Γ.lam q → CrysWith (P.PD S.K) S.emb T.ρ U → ∀ N : Lats k S.n A.m, (∀ i y, y ∈ N i ↔ ∃ x : ↥(DΔ (S.W H) T), (x : (S.W H).DD T) ∈ (S.W H).N T ∧ p.j T A q i x = y) → ∀ i x, sen ((F.D A).γ i) (N i) x = resCount (U i) 0 x := by
  first | exact @GlobalTheory.BaseSen.sen_base | exact GlobalTheory.BaseSen.sen_base | (intros; apply GlobalTheory.BaseSen.sen_base <;> assumption)
