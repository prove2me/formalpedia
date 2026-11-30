-- Prove2me | solution 1 for APSCounting893.Main.universal_resultant_single_form
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T22:53:33.249137+00:00
-- url     : https://prove2.me/submissions/95cea88c-e7b7-4c64-bde1-85633a0ee681

import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Theorems.hex_39.hex_8d.Thm_APSCounting893_Main_normalized_resultant_foundation
import Theorems.hex_bd.hex_ce.Thm_APSCounting893_Main_universal_resultant_poisson_block
import Theorems.hex_df.hex_df.Thm_ResultantVNP_lemma_2_2
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial Finset
abbrev coordinateDegreeVector {n : ℕ} (d : Fin n → ℕ) (b : ℕ) : Fin (n+1) → ℕ :=
  Fin.lastCases b d
noncomputable def coordinateCoefficientEmbedding {n : ℕ} (d : Fin n → ℕ) (b : ℕ)
    (v : ResultantVNP.CoeffVar d) : ResultantVNP.CoeffVar (coordinateDegreeVector d b) :=
  ⟨v.1.castSucc,⟨v.2.1.mapDomain Fin.castSucc,by
    rw [←Finsupp.degree_eq_sum,Finsupp.degree_mapDomain,Finsupp.degree_eq_sum,v.2.2]
    simp [coordinateDegreeVector]⟩⟩
lemma coordinateCoefficientEmbedding_injective {n : ℕ} (d : Fin n → ℕ) (b : ℕ) :
    Function.Injective (coordinateCoefficientEmbedding d b) := by
  intro v w h
  obtain ⟨i,e⟩:=v
  obtain ⟨j,f⟩:=w
  have hij : i.castSucc=j.castSucc:=congrArg Sigma.fst h
  have hij' : i=j:=Fin.castSucc_injective n hij
  subst j
  have hef : e.1.mapDomain Fin.castSucc=f.1.mapDomain Fin.castSucc :=
    congrArg (fun v : ResultantVNP.CoeffVar (coordinateDegreeVector d b)=>v.2.1) h
  have hef' : e.1=f.1:=Finsupp.mapDomain_injective (Fin.castSucc_injective n) hef
  exact congrArg (Sigma.mk i) (Subtype.ext hef')
noncomputable def resultantGenericForm {n : ℕ} (d : Fin n → ℕ) (R : Type) [CommSemiring R]
    (i : Fin n) : MvPolynomial (Fin n) (MvPolynomial (ResultantVNP.CoeffVar d) R) :=
  ∑ e : {e : Fin n →₀ ℕ // ∑ j,e j=d i},monomial e.1 (X ⟨i,e⟩)
lemma resultantGenericForm_coeff {n : ℕ} (d : Fin n → ℕ) (R : Type) [CommSemiring R]
    (i : Fin n) (e : Fin n →₀ ℕ) :
    (resultantGenericForm d R i).coeff e=
      if h : ∑ j,e j=d i then X ⟨i,⟨e,h⟩⟩ else 0 := by
  classical
  unfold resultantGenericForm
  rw [coeff_sum]
  by_cases he : ∑ j,e j=d i
  · rw [dif_pos he]
    rw [sum_eq_single (⟨e,he⟩ : {e : Fin n →₀ ℕ // ∑ j,e j=d i})]
    · simp
    · intro f hf hfe
      have hNe : f.1≠e:=fun hh=>hfe (Subtype.ext hh)
      simp [coeff_monomial,hNe]
    · simp
  · rw [dif_neg he]
    apply sum_eq_zero
    intro f hf
    have hNe : f.1≠e:=fun hh=>he (hh ▸ f.2)
    simp [coeff_monomial,hNe]
lemma resultantGenericForm_homogeneous {n : ℕ} (d : Fin n → ℕ) (R : Type) [CommSemiring R]
    (i : Fin n) : (resultantGenericForm d R i).IsHomogeneous (d i) := by
  classical
  apply IsHomogeneous.sum
  intro e he
  exact isHomogeneous_monomial _ (by rw [Finsupp.degree_eq_sum];exact e.2)
lemma resultantGenericForm_coefficient_homogeneous {n : ℕ} (d : Fin n → ℕ)
    (R : Type) [CommSemiring R] (i : Fin n) (e : Fin n →₀ ℕ) :
    ((resultantGenericForm d R i).coeff e).IsHomogeneous 1 := by
  rw [resultantGenericForm_coeff]
  split_ifs
  · exact isHomogeneous_X _ _
  · exact isHomogeneous_zero _ _ _
lemma resultantGenericForm_eval {n : ℕ} (d : Fin n → ℕ) (c : ResultantVNP.CoeffVar d → ℂ)
    (i : Fin n) :
    MvPolynomial.map (MvPolynomial.eval c) (resultantGenericForm d ℂ i)=ResultantVNP.form d c i := by
  classical
  simp only [resultantGenericForm,ResultantVNP.form,map_sum,map_monomial,eval_X]
lemma resultantGenericForm_restrict {n : ℕ} (d : Fin n → ℕ) (b : ℕ)
    (R : Type) [CommSemiring R] (i : Fin n) :
    MvPolynomial.killCompl (Fin.castSucc_injective n)
      (resultantGenericForm (coordinateDegreeVector d b) R i.castSucc)=
      MvPolynomial.map (MvPolynomial.rename (coordinateCoefficientEmbedding d b)).toRingHom
        (resultantGenericForm d R i) := by
  classical
  apply MvPolynomial.ext
  intro e
  rw [MvPolynomial.coeff_killCompl,MvPolynomial.coeff_map,resultantGenericForm_coeff,
    resultantGenericForm_coeff]
  have hDeg : ∑ j : Fin (n+1),(e.mapDomain Fin.castSucc) j=∑ j : Fin n,e j := by
    rw [←Finsupp.degree_eq_sum,Finsupp.degree_mapDomain,Finsupp.degree_eq_sum]
  simp only [hDeg,coordinateDegreeVector,Fin.lastCases_castSucc]
  split_ifs with h
  · change _ = MvPolynomial.rename (coordinateCoefficientEmbedding d b) (X ⟨i,⟨e,h⟩⟩)
    rw [MvPolynomial.rename_X]
    rfl
  · simp only [map_zero]
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
open MvPolynomial Finset
noncomputable def resultantCoefficientForm {n : ℕ} {R : Type} [CommSemiring R]
    (d : Fin n → ℕ) (c : ResultantVNP.CoeffVar d → R) (i : Fin n) :
    MvPolynomial (Fin n) R :=
  ∑ e : {e : Fin n →₀ ℕ // ∑ j,e j=d i},monomial e.1 (c ⟨i,e⟩)
lemma resultantCoefficientForm_homogeneous {n : ℕ} {R : Type} [CommSemiring R]
    (d : Fin n → ℕ) (c : ResultantVNP.CoeffVar d → R) (i : Fin n) :
    (resultantCoefficientForm d c i).IsHomogeneous (d i) := by
  classical
  apply IsHomogeneous.sum
  intro e he
  exact isHomogeneous_monomial _ (by rw [Finsupp.degree_eq_sum];exact e.2)
lemma resultantCoefficientForm_reconstruct {n : ℕ} {R : Type} [CommSemiring R]
    (d : Fin n → ℕ) (F : Fin n → MvPolynomial (Fin n) R)
    (hF : ∀ i,(F i).IsHomogeneous (d i)) (i : Fin n) :
    resultantCoefficientForm d (fun v=>(F v.1).coeff v.2.1) i=F i := by
  classical
  apply MvPolynomial.ext
  intro e
  rw [resultantCoefficientForm,coeff_sum]
  by_cases he : ∑ j,e j=d i
  · rw [sum_eq_single (⟨e,he⟩ : {e : Fin n →₀ ℕ // ∑ j,e j=d i})]
    · simp
    · intro v hv hNe
      have hNe' : v.1≠e:=fun h=>hNe (Subtype.ext h)
      simp [coeff_monomial,hNe']
    · simp
  · rw [(hF i).coeff_eq_zero (by simpa only [Finsupp.degree_eq_sum] using he)]
    apply sum_eq_zero
    intro v hv
    have hNe : v.1≠e:=fun h=>he (h ▸ v.2)
    simp [coeff_monomial,hNe]
lemma resultantGenericForm_map_eval {n : ℕ} {R : Type} [CommSemiring R]
    (d : Fin n → ℕ) (c : ResultantVNP.CoeffVar d → R) (i : Fin n) :
    MvPolynomial.map (MvPolynomial.eval c) (resultantGenericForm d R i)=
      resultantCoefficientForm d c i := by
  classical
  simp only [resultantGenericForm,resultantCoefficientForm,map_sum,map_monomial,eval_X]
lemma resultantGenericForm_map_base {n : ℕ} {R S : Type} [CommSemiring R] [CommSemiring S]
    (d : Fin n → ℕ) (f : R →+* S) (i : Fin n) :
    MvPolynomial.map (MvPolynomial.map f) (resultantGenericForm d R i)=resultantGenericForm d S i := by
  classical
  simp only [resultantGenericForm,map_sum,map_monomial,map_X]
lemma homogeneousResultant_map_light {K L : Type} [CommRing K] [CommRing L]
    (f : K →+* L) {n : ℕ} (d : Fin n → ℕ) (G : Fin n → MvPolynomial (Fin n) K) :
    f (homogeneousResultant d G)=homogeneousResultant d (fun i=>MvPolynomial.map f (G i)) := by
  unfold homogeneousResultant
  rw [MvPolynomial.eval₂_comp_left]
  have hCast : f.comp (Int.castRingHom K)=Int.castRingHom L := by ext z;simp
  rw [hCast]
  apply MvPolynomial.eval₂Hom_congr rfl _ rfl
  funext v
  rw [MvPolynomial.coeff_map]
  rfl
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

noncomputable def universalResultantSystem : ResultantVNP.ResultantSystem where
  res:=universalResultant
  spec:=by
    intro n d hn hd
    cases n with
    | zero => omega
    | succ n => exact Classical.epsilon_spec (normalized_resultant_foundation d hd).1

lemma universalResultant_homogeneous {n : ℕ} (d : Fin (n+1) → ℕ) (hd : ∀ i,0 < d i) :
    (universalResultant d).IsHomogeneous (∑ i,∏ j ∈ Finset.univ.erase i,d j) :=
  (ResultantVNP.lemma_2_2 universalResultantSystem (by omega) d hd).2.2.1

lemma universalResultant_totalDegree_le {n : ℕ} (d : Fin (n+1) → ℕ) (hd : ∀ i,0 < d i) :
    (universalResultant d).totalDegree ≤ ∑ i,∏ j ∈ Finset.univ.erase i,d j := by
  have hh:=universalResultant_homogeneous d hd
  exact hh.totalDegree_le

end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
open MvPolynomial
noncomputable def resultantDiagonalPoint {n : ℕ} (d : Fin n → ℕ) (R : Type) [CommRing R]
    (v : ResultantVNP.CoeffVar d) : R :=
  if v.2.1=Finsupp.single v.1 (d v.1) then 1 else 0
lemma eval_universalResultant_diagonal {n : ℕ} (d : Fin n → ℕ) (hn : 0 < n)
    (hd : ∀ i,0 < d i) (R : Type) [CommRing R] :
    MvPolynomial.eval (resultantDiagonalPoint d R)
      (MvPolynomial.map (Int.castRingHom R) (universalResultant d))=1 := by
  classical
  have h:=congrArg (Int.castRingHom R) ((universalResultantSystem.spec d hn hd).2.1)
  rw [MvPolynomial.map_eval] at h
  rw [MvPolynomial.eval_map]
  change MvPolynomial.eval₂ (Int.castRingHom R)
    (fun v : ResultantVNP.CoeffVar d=>if v.2.1=Finsupp.single v.1 (d v.1) then (1 : R) else 0)
    (universalResultant d)=1
  simpa [Function.comp_def,universalResultantSystem] using h
lemma resultantCoefficientForm_diagonal {n : ℕ} (d : Fin n → ℕ)
    (R : Type) [CommRing R] (i : Fin n) :
    resultantCoefficientForm d (resultantDiagonalPoint d R) i=(MvPolynomial.X i)^d i := by
  classical
  have hCoeff : (fun v : ResultantVNP.CoeffVar d=>
      (MvPolynomial.X v.1^d v.1 : MvPolynomial (Fin n) R).coeff v.2.1)=resultantDiagonalPoint d R := by
    funext v
    simp only [resultantDiagonalPoint,MvPolynomial.coeff_X_pow,eq_comm]
  rw [←hCoeff]
  exact resultantCoefficientForm_reconstruct d (fun i=>MvPolynomial.X i^d i)
    (fun i=>MvPolynomial.isHomogeneous_X_pow i (d i)) i
lemma homogeneousResultant_pure_powers_light {n : ℕ} (d : Fin n → ℕ) (hn : 0 < n)
    (hd : ∀ i,0 < d i) (R : Type) [CommRing R] :
    homogeneousResultant d (fun i=>(MvPolynomial.X i : MvPolynomial (Fin n) R)^d i)=1 := by
  classical
  have h:=eval_universalResultant_diagonal d hn hd R
  rw [MvPolynomial.eval_map] at h
  unfold homogeneousResultant
  convert h using 1
  apply MvPolynomial.eval₂Hom_congr rfl _ rfl
  funext v
  simp only [resultantDiagonalPoint,MvPolynomial.coeff_X_pow,eq_comm]
lemma coordinateDiagonalPoint_comp {n : ℕ} (d : Fin n → ℕ) (b : ℕ)
    (R : Type) [CommRing R] :
    resultantDiagonalPoint (coordinateDegreeVector d b) R ∘ coordinateCoefficientEmbedding d b=
      resultantDiagonalPoint d R := by
  classical
  funext v
  have hEq :
      (v.2.1.mapDomain Fin.castSucc=Finsupp.single v.1.castSucc (d v.1)) ↔
        v.2.1=Finsupp.single v.1 (d v.1) := by
    rw [←Finsupp.mapDomain_single]
    exact (Finsupp.mapDomain_injective (Fin.castSucc_injective n)).eq_iff
  simp only [Function.comp_apply,resultantDiagonalPoint,coordinateCoefficientEmbedding,
    coordinateDegreeVector,Fin.lastCases_castSucc,hEq]
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
lemma single_form_resultant
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K] (b : ℕ) (hb : 0 < b)
    (phi : MvPolynomial (Fin 1) K) (hPhi : phi.IsHomogeneous b) :
    homogeneousResultant (fun _ : Fin 1=>b) (fun _=>phi)=
      MvPolynomial.eval (fun _ : Fin 1=>1) phi := by
  classical
  let d : Fin 1 → ℕ:=fun _=>b
  let F : Fin 1 → MvPolynomial (Fin 1) K:=fun _=>phi
  let point : Fin 1 → K:=fun _=>1
  have hOther : ∀ j : Fin 1,j≠0 → (F j).IsHomogeneous (d j) := by
    intro j hj
    exact (hj (Subsingleton.elim j 0)).elim
  have hCard : (({point} : Finset (Fin 1 → K))).card=
      ∏ j ∈ Finset.univ.erase (0 : Fin 1),d j := by simp [d]
  have hPoints : ∀ p ∈ ({point} : Finset (Fin 1 → K)),p 0=1 ∧
      ∀ j : Fin 1,j≠0 → MvPolynomial.eval p (F j)=0 := by
    intro p hp
    have hp' : p=point:=Finset.mem_singleton.mp hp
    subst p
    refine ⟨rfl,?_⟩
    intro j hj
    exact (hj (Subsingleton.elim j 0)).elim
  have h:=universal_resultant_poisson_block d (fun _=>hb) 0 F hOther
    (({point} : Finset (Fin 1 → K))) hCard hPoints phi hPhi
  have hFirst : Function.update F 0 phi=F := by
    funext i
    have hi : i=0:=Subsingleton.elim i 0
    subst i
    rw [Function.update_self]
  have hSecond : Function.update F 0 (MvPolynomial.X 0^b)=
      (fun i : Fin 1=>(MvPolynomial.X i : MvPolynomial (Fin 1) K)^d i) := by
    funext i
    have hi : i=0:=Subsingleton.elim i 0
    subst i
    rw [Function.update_self]
  rw [hFirst,hSecond,homogeneousResultant_pure_powers_light d (by decide) (fun _=>hb) K,
    one_mul,Finset.prod_singleton] at h
  exact h
end APSCounting893.Main
end Component_4

open APSCounting893.Main
theorem solution
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K] (b : ℕ) (hb : 0 < b)
    (phi : MvPolynomial (Fin 1) K) (hPhi : phi.IsHomogeneous b) :
    homogeneousResultant (fun _ : Fin 1=>b) (fun _=>phi)=
      MvPolynomial.eval (fun _ : Fin 1=>1) phi := by
  exact single_form_resultant b hb phi hPhi
