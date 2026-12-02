-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_support_excision_qi
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:22:20.644827+00:00
-- url     : https://prove2.me/submissions/9fe585e8-974f-4779-b1a5-1d6402f7fb77

import Definitions.hex_d2.hex_a3.Def_HodgeComputerFormal_CechDeRham_SupportExcisionHelpers
import Theorems.hex_6c.hex_5a.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cechDeRham_support_excision_affine
import Theorems.hex_69.hex_fe.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cechDeRham_support_excision_le

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u

section ExcisionQiProof

variable {K : Type u} [CommRing K]

private theorem fibComp_five_lemma_7 {A₁ B₁ C₁ A₂ B₂ C₂ : KComplex.{u, u} K}
    {f₁ : KChainMap A₁ B₁} {g₁ : KChainMap B₁ C₁}
    {f₂ : KChainMap A₂ B₂} {g₂ : KChainMap B₂ C₂}
    (pA : KChainMap A₁ A₂) (pB : KChainMap B₁ B₂) (pC : KChainMap C₁ C₂)
    (h1 : f₂.comp pA = pB.comp f₁) (h2 : g₂.comp pB = pC.comp g₁)
    (hL : (KComplex.fibMap pA pB h1).IsQuasiIso) (hR : (KComplex.fibMap pB pC h2).IsQuasiIso) :
    (KComplex.fibMap pA pC (by rw [KChainMap.comp_assoc, h1, ← KChainMap.comp_assoc, h2,
      KChainMap.comp_assoc])).IsQuasiIso :=
  KComplex.fibComp_five_lemma pA pB pC h1 h2
    (by rw [KChainMap.comp_assoc, h1, ← KChainMap.comp_assoc, h2, KChainMap.comp_assoc]) hL hR

private theorem ExcisionCoverQuad.isQuasiIso_of_isAffineOpen {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {U V : X.Opens}
    (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤) (Q : ExcisionCoverQuad U V) :
    (Q.map sX).IsQuasiIso :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_support_excision_affine sX hV hUV Q

private lemma ExcisionCoverQuad.isQuasiIso_of_le {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {U V V₁ : X.Opens} (hV₁V : V₁ ≤ V) (hUV₁ : U ⊔ V₁ = ⊤)
    (CovV₁ : FinAffineCover V₁.toScheme)
    (hQ₁ : ∀ Q₁ : ExcisionCoverQuad U V₁, (Q₁.map sX).IsQuasiIso)
    (hQ₂ : ∀ Q₂ : ExcisionCoverQuad (V.ι ⁻¹ᵁ U) (V.ι ⁻¹ᵁ V₁), (Q₂.map (V.ι ≫ sX)).IsQuasiIso)
    (Q : ExcisionCoverQuad U V) : (Q.map sX).IsQuasiIso :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_support_excision_le sX hV₁V hUV₁ CovV₁ hQ₁ hQ₂ Q

theorem ExcisionCoverQuad.isQuasiIso_of_sup_eq_top {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {U V : X.Opens} (hUV : U ⊔ V = ⊤)
    (Q : ExcisionCoverQuad U V) : (Q.map sX).IsQuasiIso := by
  suffices hgen : ∀ (k : ℕ) (X' : Scheme.{u}) [X'.IsSeparated]
      (sX' : X' ⟶ Spec (CommRingCat.of K)) (U' V' : X'.Opens) (hUV' : U' ⊔ V' = ⊤)
      (Q' : ExcisionCoverQuad U' V'),
      (∃ W : Fin k → X'.Opens, (∀ i, IsAffineOpen (W i)) ∧ ⨆ i, W i = V') →
      (Q'.map sX').IsQuasiIso from
    hgen Q.CovV.m X sX U V hUV Q ⟨Q.CovV.toAmbient, Q.CovV.toAmbient_isAffine, Q.CovV.toAmbient_iSup⟩
  intro k
  induction k with
  | zero =>
    intro X' _ sX' U' V' hUV' Q' ⟨Wfam, _, hWsup⟩
    have hVbot : V' = ⊥ := by
      rw [← hWsup]; refine SetLike.ext fun x => ?_
      simp only [Opens.mem_iSup]
      exact ⟨fun ⟨i, _⟩ => Fin.elim0 i, False.elim⟩
    have hUtop : U' = ⊤ := by rw [hVbot, sup_bot_eq] at hUV'; exact hUV'
    have : IsIso U'.ι := by
      rw [isIso_iff_isOpenImmersion_and_surjective]
      exact ⟨inferInstance, ⟨fun x => ⟨⟨x, hUtop.symm ▸ trivial⟩, rfl⟩⟩⟩
    have : IsIso (X'.homOfLE (inf_le_right : U' ⊓ V' ≤ V')) := by
      rw [isIso_iff_isOpenImmersion_and_surjective]
      refine ⟨inferInstance, ⟨fun x => ⟨⟨x.1, ⟨hUtop.symm ▸ trivial, x.2⟩⟩, ?_⟩⟩⟩
      exact Subtype.ext (congrArg
        (fun f : (U' ⊓ V').toScheme ⟶ X' => f.base ⟨x.1, ⟨hUtop.symm ▸ trivial, x.2⟩⟩)
        (Scheme.homOfLE_ι X' (inf_le_right : U' ⊓ V' ≤ V')))
    intro d
    have hsub1 : Subsingleton ((supportComplex (j := U'.ι) (sX := sX') rfl
        Q'.CovX Q'.CovU Q'.ρX Q'.hρX).H d) :=
      @Equiv.subsingleton _ _
        (H_dR_support_equiv (j := U'.ι) (sX := sX') rfl ⟨Q'.CovX⟩ ⟨Q'.CovU⟩ Q'.CovX Q'.CovU
          Q'.ρX Q'.hρX d).toEquiv
        (H_dR_support_vanish_of_isIso (j := U'.ι) (sX := sX') rfl ⟨Q'.CovX⟩ ⟨Q'.CovU⟩ d)
    have hsub2 : Subsingleton ((supportComplex (j := X'.homOfLE (inf_le_right : U' ⊓ V' ≤ V'))
        (sX := V'.ι ≫ sX') (by rw [← Category.assoc, Scheme.homOfLE_ι])
        Q'.CovV Q'.CovUV Q'.ρV Q'.hρV).H d) :=
      @Equiv.subsingleton _ _
        (H_dR_support_equiv (j := X'.homOfLE (inf_le_right : U' ⊓ V' ≤ V')) (sX := V'.ι ≫ sX')
          (by rw [← Category.assoc, Scheme.homOfLE_ι]) ⟨Q'.CovV⟩ ⟨Q'.CovUV⟩ Q'.CovV Q'.CovUV
          Q'.ρV Q'.hρV d).toEquiv
        (H_dR_support_vanish_of_isIso (j := X'.homOfLE (inf_le_right : U' ⊓ V' ≤ V'))
          (sX := V'.ι ≫ sX') (by rw [← Category.assoc, Scheme.homOfLE_ι]) ⟨Q'.CovV⟩ ⟨Q'.CovUV⟩ d)
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  | succ k ih =>
    intro X' _ sX' U' V' hUV' Q' ⟨Wfam, hWaff, hWsup⟩
    let W : X'.Opens := Wfam (Fin.last k)
    have hW_aff : IsAffineOpen W := hWaff (Fin.last k)
    have hW_le : W ≤ V' := hWsup ▸ le_iSup Wfam (Fin.last k)
    let fV₁ : Fin k → X'.Opens := fun i => Wfam i.castSucc
    let V₁ : X'.Opens := ⨆ i : Fin k, fV₁ i
    have hV₁_le : V₁ ≤ V' := iSup_le fun i => hWsup ▸ le_iSup Wfam i.castSucc
    have hV_split : V₁ ⊔ W = V' := by
      rw [← hWsup]; apply Opens.ext; ext x
      change x ∈ (⨆ i : Fin k, fV₁ i) ⊔ W ↔ x ∈ ⨆ j, Wfam j
      simp only [Opens.mem_sup, Opens.mem_iSup]
      constructor
      · rintro (⟨i, hi⟩ | hw)
        · exact ⟨i.castSucc, hi⟩
        · exact ⟨Fin.last k, hw⟩
      · rintro ⟨j, hj⟩
        revert hj
        exact Fin.lastCases (fun hj => Or.inr hj) (fun i hj => Or.inl ⟨i, hj⟩) j
    let CovV₁ : FinAffineCover V₁.toScheme := FinAffineCover.ofOpensFamily fV₁
      (fun i => le_iSup fV₁ i) (fun i => hWaff i.castSucc) rfl
    let U₁ : X'.Opens := U' ⊔ W
    have hU₁V₁ : U₁ ⊔ V₁ = ⊤ := by
      rw [← hUV', ← hV_split]; simp only [U₁, sup_assoc, sup_comm W V₁]
    have hU₁_cap_V : U₁ ⊓ V' = (U' ⊓ V') ⊔ W := by
      apply Opens.ext; ext x
      change x ∈ (U' ⊔ W) ⊓ V' ↔ x ∈ (U' ⊓ V') ⊔ W
      simp only [Opens.mem_inf, Opens.mem_sup]
      exact ⟨fun ⟨h1, hv⟩ => h1.imp (fun hu => ⟨hu, hv⟩) id,
        fun h => h.elim (fun ⟨hu, hv⟩ => ⟨Or.inl hu, hv⟩) (fun hw => ⟨Or.inr hw, hW_le hw⟩)⟩
    let CovU' := Q'.CovU
    let CovUV' := CovU'.interOpens Q'.CovV
    let b0 := CovUV'.toAmbient
    let b1 := CovU'.toAmbient
    let b2 : Fin 1 → X'.Opens := fun _ => W
    let b3 := fV₁
    let n0 := CovUV'.m
    let n1 := CovU'.m
    let fU : Fin (n0 + n1) → X'.Opens := Fin.append b0 b1
    let fU₁V : Fin (n0 + 1) → X'.Opens := Fin.append b0 b2
    let fU₁ : Fin ((n0 + n1) + 1) → X'.Opens := Fin.append fU b2
    let fV : Fin ((n0 + 1) + k) → X'.Opens := Fin.append fU₁V b3
    let fX : Fin (((n0 + n1) + 1) + k) → X'.Opens := Fin.append fU₁ b3
    let CovU_b : FinAffineCover U'.toScheme := FinAffineCover.ofOpensFamily fU
      (fun t => by
        refine Fin.addCases (fun i => ?_) (fun j => ?_) t
        · simp only [fU, Fin.append_left]; exact (CovUV'.toAmbient_le i).trans inf_le_left
        · simp only [fU, Fin.append_right]; exact CovU'.toAmbient_le j)
      (fun t => by
        refine Fin.addCases (fun i => ?_) (fun j => ?_) t
        · simp only [fU, Fin.append_left]; exact CovUV'.toAmbient_isAffine i
        · simp only [fU, Fin.append_right]; exact CovU'.toAmbient_isAffine j)
      (by
        apply Opens.ext; ext x
        change x ∈ ⨆ t, fU t ↔ x ∈ U'
        simp only [Opens.mem_iSup]
        constructor
        · rintro ⟨t, ht⟩
          revert ht
          refine Fin.addCases (fun i ht => ?_) (fun j ht => ?_) t
          · simp only [fU, Fin.append_left] at ht; exact (CovUV'.toAmbient_le i ht).1
          · simp only [fU, Fin.append_right] at ht; exact CovU'.toAmbient_le j ht
        · intro hx
          have h' : x ∈ ⨆ j, b1 j := by rw [CovU'.toAmbient_iSup]; exact hx
          rw [Opens.mem_iSup] at h'; obtain ⟨j, hj⟩ := h'
          exact ⟨Fin.natAdd n0 j, by simp only [fU, Fin.append_right]; exact hj⟩)
    let CovU₁V_b : FinAffineCover (U₁ ⊓ V').toScheme := FinAffineCover.ofOpensFamily fU₁V
      (fun t => by
        refine Fin.addCases (fun i => ?_) (fun _ => ?_) t
        · simp only [fU₁V, Fin.append_left]; exact (CovUV'.toAmbient_le i).trans (inf_le_inf_right V' le_sup_left)
        · simp only [fU₁V, Fin.append_right]; exact le_inf le_sup_right hW_le)
      (fun t => by
        refine Fin.addCases (fun i => ?_) (fun _ => ?_) t
        · simp only [fU₁V, Fin.append_left]; exact CovUV'.toAmbient_isAffine i
        · simp only [fU₁V, Fin.append_right]; exact hW_aff)
      (by
        rw [hU₁_cap_V]
        apply Opens.ext; ext x
        change x ∈ ⨆ t, fU₁V t ↔ x ∈ (U' ⊓ V') ⊔ W
        simp only [Opens.mem_iSup, Opens.mem_sup]
        constructor
        · rintro ⟨t, ht⟩
          revert ht
          refine Fin.addCases (fun i ht => ?_) (fun _ ht => ?_) t
          · simp only [fU₁V, Fin.append_left] at ht; exact Or.inl (CovUV'.toAmbient_le i ht)
          · simp only [fU₁V, Fin.append_right] at ht; exact Or.inr ht
        · rintro (hx | hx)
          · have h' : x ∈ ⨆ i, b0 i := by rw [CovUV'.toAmbient_iSup]; exact hx
            rw [Opens.mem_iSup] at h'; obtain ⟨i, hi⟩ := h'
            exact ⟨Fin.castAdd 1 i, by simp only [fU₁V, Fin.append_left]; exact hi⟩
          · exact ⟨Fin.natAdd n0 0, by simp only [fU₁V, Fin.append_right]; exact hx⟩)
    let CovU₁_b : FinAffineCover U₁.toScheme := FinAffineCover.ofOpensFamily fU₁
      (fun t => by
        refine Fin.addCases (fun s => ?_) (fun _ => ?_) t
        · simp only [fU₁, Fin.append_left]
          refine Fin.addCases (fun i => ?_) (fun j => ?_) s
          · simp only [fU, Fin.append_left]; exact (CovUV'.toAmbient_le i).trans (inf_le_left.trans le_sup_left)
          · simp only [fU, Fin.append_right]; exact (CovU'.toAmbient_le j).trans le_sup_left
        · simp only [fU₁, Fin.append_right]; exact le_sup_right)
      (fun t => by
        refine Fin.addCases (fun s => ?_) (fun _ => ?_) t
        · simp only [fU₁, Fin.append_left]
          refine Fin.addCases (fun i => ?_) (fun j => ?_) s
          · simp only [fU, Fin.append_left]; exact CovUV'.toAmbient_isAffine i
          · simp only [fU, Fin.append_right]; exact CovU'.toAmbient_isAffine j
        · simp only [fU₁, Fin.append_right]; exact hW_aff)
      (by
        apply Opens.ext; ext x
        change x ∈ ⨆ t, fU₁ t ↔ x ∈ U' ⊔ W
        simp only [Opens.mem_iSup, Opens.mem_sup]
        constructor
        · rintro ⟨t, ht⟩
          revert ht
          refine Fin.addCases (fun s ht => ?_) (fun _ ht => ?_) t
          · simp only [fU₁, Fin.append_left] at ht
            revert ht
            refine Fin.addCases (fun i ht => ?_) (fun j ht => ?_) s
            · simp only [fU, Fin.append_left] at ht; exact Or.inl (CovUV'.toAmbient_le i ht).1
            · simp only [fU, Fin.append_right] at ht; exact Or.inl (CovU'.toAmbient_le j ht)
          · simp only [fU₁, Fin.append_right] at ht; exact Or.inr ht
        · rintro (hx | hx)
          · have h' : x ∈ ⨆ j, b1 j := by rw [CovU'.toAmbient_iSup]; exact hx
            rw [Opens.mem_iSup] at h'; obtain ⟨j, hj⟩ := h'
            exact ⟨Fin.castAdd 1 (Fin.natAdd n0 j),
              by simp only [fU₁, fU, Fin.append_left, Fin.append_right]; exact hj⟩
          · exact ⟨Fin.natAdd (n0 + n1) 0, by simp only [fU₁, Fin.append_right]; exact hx⟩)
    let CovV_b : FinAffineCover V'.toScheme := FinAffineCover.ofOpensFamily fV
      (fun t => by
        refine Fin.addCases (fun s => ?_) (fun j => ?_) t
        · simp only [fV, Fin.append_left]
          refine Fin.addCases (fun i => ?_) (fun _ => ?_) s
          · simp only [fU₁V, Fin.append_left]; exact (CovUV'.toAmbient_le i).trans inf_le_right
          · simp only [fU₁V, Fin.append_right]; exact hW_le
        · simp only [fV, Fin.append_right]; exact hWsup ▸ le_iSup Wfam j.castSucc)
      (fun t => by
        refine Fin.addCases (fun s => ?_) (fun j => ?_) t
        · simp only [fV, Fin.append_left]
          refine Fin.addCases (fun i => ?_) (fun _ => ?_) s
          · simp only [fU₁V, Fin.append_left]; exact CovUV'.toAmbient_isAffine i
          · simp only [fU₁V, Fin.append_right]; exact hW_aff
        · simp only [fV, Fin.append_right]; exact hWaff j.castSucc)
      (by
        rw [← hV_split]
        apply Opens.ext; ext x
        change x ∈ ⨆ t, fV t ↔ x ∈ V₁ ⊔ W
        simp only [Opens.mem_iSup, Opens.mem_sup]
        constructor
        · rintro ⟨t, ht⟩
          revert ht
          refine Fin.addCases (fun s ht => ?_) (fun j ht => ?_) t
          · simp only [fV, Fin.append_left] at ht
            revert ht
            refine Fin.addCases (fun i ht => ?_) (fun _ ht => ?_) s
            · simp only [fU₁V, Fin.append_left] at ht
              have hv : x ∈ V' := (CovUV'.toAmbient_le i ht).2
              rw [← hV_split] at hv; exact hv
            · simp only [fU₁V, Fin.append_right] at ht; exact Or.inr ht
          · simp only [fV, Fin.append_right] at ht; exact Or.inl (le_iSup fV₁ j ht)
        · rintro (hx | hx)
          · rw [Opens.mem_iSup] at hx; obtain ⟨j, hj⟩ := hx
            exact ⟨Fin.natAdd (n0 + 1) j, by simp only [fV, Fin.append_right]; exact hj⟩
          · exact ⟨Fin.castAdd k (Fin.natAdd n0 0),
              by simp only [fV, fU₁V, Fin.append_left, Fin.append_right]; exact hx⟩)
    let CovX_b : FinAffineCover X' :=
      { m := ((n0 + n1) + 1) + k
        open_ := fX
        isAffine := fun t => by
          refine Fin.addCases (fun s => ?_) (fun j => ?_) t
          · simp only [fX, Fin.append_left]
            refine Fin.addCases (fun r => ?_) (fun _ => ?_) s
            · simp only [fU₁, Fin.append_left]
              refine Fin.addCases (fun i => ?_) (fun j => ?_) r
              · simp only [fU, Fin.append_left]; exact CovUV'.toAmbient_isAffine i
              · simp only [fU, Fin.append_right]; exact CovU'.toAmbient_isAffine j
            · simp only [fU₁, Fin.append_right]; exact hW_aff
          · simp only [fX, Fin.append_right]; exact hWaff j.castSucc
        covers := by
          rw [← hU₁V₁]
          apply Opens.ext; ext x
          change x ∈ ⨆ t, fX t ↔ x ∈ (U' ⊔ W) ⊔ V₁
          simp only [Opens.mem_iSup, Opens.mem_sup]
          constructor
          · rintro ⟨t, ht⟩
            revert ht
            refine Fin.addCases (fun s ht => ?_) (fun j ht => ?_) t
            · simp only [fX, Fin.append_left] at ht
              revert ht
              refine Fin.addCases (fun r ht => ?_) (fun _ ht => ?_) s
              · simp only [fU₁, Fin.append_left] at ht
                revert ht
                refine Fin.addCases (fun i ht => ?_) (fun j ht => ?_) r
                · simp only [fU, Fin.append_left] at ht; exact Or.inl (Or.inl (CovUV'.toAmbient_le i ht).1)
                · simp only [fU, Fin.append_right] at ht; exact Or.inl (Or.inl (CovU'.toAmbient_le j ht))
              · simp only [fU₁, Fin.append_right] at ht; exact Or.inl (Or.inr ht)
            · simp only [fX, Fin.append_right] at ht; exact Or.inr (le_iSup fV₁ j ht)
          · rintro ((hx | hx) | hx)
            · have h' : x ∈ ⨆ j, b1 j := by rw [CovU'.toAmbient_iSup]; exact hx
              rw [Opens.mem_iSup] at h'; obtain ⟨j, hj⟩ := h'
              exact ⟨Fin.castAdd k (Fin.castAdd 1 (Fin.natAdd n0 j)),
                by simp only [fX, fU₁, fU, Fin.append_left, Fin.append_right]; exact hj⟩
            · exact ⟨Fin.castAdd k (Fin.natAdd (n0 + n1) 0),
                by simp only [fX, fU₁, Fin.append_left, Fin.append_right]; exact hx⟩
            · rw [Opens.mem_iSup] at hx; obtain ⟨j, hj⟩ := hx
              exact ⟨Fin.natAdd ((n0 + n1) + 1) j, by simp only [fX, Fin.append_right]; exact hj⟩ }
    let iU_U₁ : Fin (n0 + n1) → Fin ((n0 + n1) + 1) := Fin.castAdd 1
    let iU₁_X : Fin ((n0 + n1) + 1) → Fin (((n0 + n1) + 1) + k) := Fin.castAdd k
    let iUV_U₁V : Fin n0 → Fin (n0 + 1) := Fin.castAdd 1
    let iU₁V_V : Fin (n0 + 1) → Fin ((n0 + 1) + k) := Fin.castAdd k
    let pUV_U : Fin n0 → Fin (n0 + n1) := Fin.castAdd n1
    let pU₁V_U₁ : Fin (n0 + 1) → Fin ((n0 + n1) + 1) :=
      Fin.addCases (fun i => Fin.castAdd 1 (Fin.castAdd n1 i)) (fun r => Fin.natAdd (n0 + n1) r)
    let pV_X : Fin ((n0 + 1) + k) → Fin (((n0 + n1) + 1) + k) :=
      Fin.addCases (fun s => Fin.castAdd k (pU₁V_U₁ s)) (fun j => Fin.natAdd ((n0 + n1) + 1) j)
    have hiU₁_X : ∀ s, CovU₁_b.open_ s ≤ U₁.ι ⁻¹ᵁ CovX_b.open_ (iU₁_X s) := fun s x hx => by
      let s' : Fin ((n0 + n1) + 1) := s
      change U₁.ι x ∈ fX (Fin.castAdd k s'); simp only [fX, Fin.append_left]; exact hx
    have hiU_U₁ : ∀ t, CovU_b.open_ t ≤ (X'.homOfLE (le_sup_left : U' ≤ U₁)) ⁻¹ᵁ CovU₁_b.open_ (iU_U₁ t) :=
      fun t x hx => by
        let t' : Fin (n0 + n1) := t
        change U₁.ι (X'.homOfLE (le_sup_left : U' ≤ U₁) x) ∈ fU₁ (Fin.castAdd 1 t')
        rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; simp only [fU₁, Fin.append_left]; exact hx
    have hiU₁V_V : ∀ s, CovU₁V_b.open_ s ≤
        (X'.homOfLE (inf_le_right : U₁ ⊓ V' ≤ V')) ⁻¹ᵁ CovV_b.open_ (iU₁V_V s) := fun s x hx => by
      let s' : Fin (n0 + 1) := s
      change V'.ι (X'.homOfLE (inf_le_right : U₁ ⊓ V' ≤ V') x) ∈ fV (Fin.castAdd k s')
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; simp only [fV, Fin.append_left]; exact hx
    have hiUV_U₁V : ∀ i, CovUV'.open_ i ≤
        (X'.homOfLE (inf_le_inf_right V' (le_sup_left : U' ≤ U₁))) ⁻¹ᵁ CovU₁V_b.open_ (iUV_U₁V i) :=
      fun i x hx => by
        change (U₁ ⊓ V').ι (X'.homOfLE (inf_le_inf_right V' (le_sup_left : U' ≤ U₁)) x) ∈
          fU₁V (Fin.castAdd 1 i)
        rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; simp only [fU₁V, Fin.append_left]
        exact ⟨x, hx, rfl⟩
    have hpU₁V_U₁ : ∀ s, CovU₁V_b.open_ s ≤
        (X'.homOfLE (inf_le_left : U₁ ⊓ V' ≤ U₁)) ⁻¹ᵁ CovU₁_b.open_ (pU₁V_U₁ s) := fun s x hx => by
      let s' : Fin (n0 + 1) := s
      change (U₁ ⊓ V').ι x ∈ fU₁V s' at hx
      change U₁.ι (X'.homOfLE (inf_le_left : U₁ ⊓ V' ≤ U₁) x) ∈ fU₁ (pU₁V_U₁ s')
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
      revert hx
      refine Fin.addCases (fun i hx => ?_) (fun r hx => ?_) s'
      · simp only [pU₁V_U₁, Fin.addCases_left, fU₁, Fin.append_left, fU]
        simpa only [fU₁V, Fin.append_left] using hx
      · simp only [pU₁V_U₁, Fin.addCases_right, fU₁, Fin.append_right]
        simpa only [fU₁V, Fin.append_right] using hx
    let Q_b : ExcisionCoverQuad U' V' :=
      { CovX := CovX_b, CovU := CovU_b, CovV := CovV_b, CovUV := CovUV'
        ρX := iU₁_X ∘ iU_U₁
        hρX := fun t x hx => by
          let t' : Fin (n0 + n1) := t
          change U'.ι x ∈ fX (Fin.castAdd k (Fin.castAdd 1 t'))
          simp only [fX, fU₁, Fin.append_left]; exact hx
        ρV := iU₁V_V ∘ iUV_U₁V
        hρV := fun i x hx => by
          change V'.ι (X'.homOfLE (inf_le_right : U' ⊓ V' ≤ V') x) ∈
            fV (Fin.castAdd k (Fin.castAdd 1 i))
          rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
          simp only [fV, fU₁V, Fin.append_left]
          exact ⟨x, hx, rfl⟩
        πV := pV_X
        hπV := fun t x hx => by
          let t' : Fin ((n0 + 1) + k) := t
          change V'.ι x ∈ fV t' at hx
          change V'.ι x ∈ fX (pV_X t')
          revert hx
          refine Fin.addCases (fun s hx => ?_) (fun j hx => ?_) t'
          · simp only [pV_X, Fin.addCases_left, fX, Fin.append_left]
            simp only [fV, Fin.append_left] at hx
            revert hx
            refine Fin.addCases (fun i hx => ?_) (fun r hx => ?_) s
            · simp only [pU₁V_U₁, Fin.addCases_left, fU₁, Fin.append_left, fU]
              simpa only [fU₁V, Fin.append_left] using hx
            · simp only [pU₁V_U₁, Fin.addCases_right, fU₁, Fin.append_right]
              simpa only [fU₁V, Fin.append_right] using hx
          · simp only [pV_X, Fin.addCases_right, fX, Fin.append_right]
            simpa only [fV, Fin.append_right] using hx
        πUV := pUV_U
        hπUV := fun i x hx => by
          change U'.ι (X'.homOfLE (inf_le_left : U' ⊓ V' ≤ U') x) ∈ fU (Fin.castAdd n1 i)
          rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; simp only [fU, Fin.append_left]
          exact ⟨x, hx, rfl⟩
        hidx := by
          funext i
          let i' : Fin n0 := i
          change pV_X (iU₁V_V (iUV_U₁V i')) = iU₁_X (iU_U₁ (pUV_U i'))
          simp [pV_X, pU₁V_U₁, iU₁V_V, iUV_U₁V, iU₁_X, iU_U₁, pUV_U] }
    rw [Q'.isQuasiIso_iff sX' Q_b]
    -- Step A: Left square `Fib(X' → U₁) → Fib(V' → U₁ ⊓ V')` via `isQuasiIso_of_le` + IH (`k`)!
    let Q_L : ExcisionCoverQuad U₁ V' :=
      { CovX := CovX_b, CovU := CovU₁_b, CovV := CovV_b, CovUV := CovU₁V_b
        ρX := iU₁_X, hρX := hiU₁_X, ρV := iU₁V_V, hρV := hiU₁V_V
        πV := pV_X, hπV := Q_b.hπV, πUV := pU₁V_U₁, hπUV := hpU₁V_U₁
        hidx := by
          funext s
          let s' : Fin (n0 + 1) := s
          change pV_X (iU₁V_V s') = iU₁_X (pU₁V_U₁ s')
          simp [pV_X, iU₁V_V, iU₁_X] }
    have hL_qis : (Q_L.map sX').IsQuasiIso := by
      have hV_sup : (V'.ι ⁻¹ᵁ U₁) ⊔ (V'.ι ⁻¹ᵁ V₁) = ⊤ := by
        apply Opens.ext; ext x
        change x.1 ∈ U₁ ∨ x.1 ∈ V₁ ↔ True
        have hx : x.1 ∈ U₁ ⊔ V₁ := by rw [hU₁V₁]; trivial
        exact ⟨fun _ => trivial, fun _ => hx⟩
      have hV₁_aff_in_V : ∀ i : Fin k, IsAffineOpen (V'.ι ⁻¹ᵁ fV₁ i) := fun i => by
        rw [← V'.ι.isAffineOpen_iff_of_isOpenImmersion,
            Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
            inf_eq_right.mpr ((le_iSup fV₁ i).trans hV₁_le)]
        exact hWaff i.castSucc
      have hV₁_sup_in_V : (⨆ i : Fin k, V'.ι ⁻¹ᵁ fV₁ i) = V'.ι ⁻¹ᵁ V₁ := by
        apply Opens.ext; ext x
        change (x ∈ ⨆ i : Fin k, V'.ι ⁻¹ᵁ fV₁ i) ↔ x.1 ∈ ⨆ i : Fin k, fV₁ i
        simp only [Opens.mem_iSup]; rfl
      exact ExcisionCoverQuad.isQuasiIso_of_le sX' hV₁_le hU₁V₁ CovV₁
        (fun Q₁ => ih X' sX' U₁ V₁ hU₁V₁ Q₁ ⟨fV₁, fun i => hWaff i.castSucc, rfl⟩)
        (fun Q₂ => ih V'.toScheme (V'.ι ≫ sX') (V'.ι ⁻¹ᵁ U₁) (V'.ι ⁻¹ᵁ V₁) hV_sup Q₂
          ⟨fun i => V'.ι ⁻¹ᵁ fV₁ i, hV₁_aff_in_V, hV₁_sup_in_V⟩)
        Q_L
    -- Step B: Right square `Fib(U₁ → U') → Fib(U₁ ⊓ V' → U' ⊓ V')` via `isQuasiIso_of_le` + affine `W`!
    have hR_sq := pullbackChainMap_comm_sq
      (sA := U₁.ι ≫ sX') (sB := (U₁ ⊓ V').ι ≫ sX') (sC := U'.ι ≫ sX') (sD := (U' ⊓ V').ι ≫ sX')
      (f1 := X'.homOfLE (inf_le_left : U₁ ⊓ V' ≤ U₁))
      (f2 := X'.homOfLE (le_sup_left : U' ≤ U₁))
      (g1 := X'.homOfLE (inf_le_inf_right V' (le_sup_left : U' ≤ U₁)))
      (g2 := X'.homOfLE (inf_le_left : U' ⊓ V' ≤ U'))
      (by rw [← Category.assoc, Scheme.homOfLE_ι])
      (by rw [← Category.assoc, Scheme.homOfLE_ι])
      (by rw [← Category.assoc, Scheme.homOfLE_ι])
      (by rw [← Category.assoc, Scheme.homOfLE_ι])
      (by rw [← cancel_mono U₁.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
          Scheme.homOfLE_ι, Scheme.homOfLE_ι, Scheme.homOfLE_ι])
      CovU₁_b CovU₁V_b CovU_b CovUV' pU₁V_U₁ hpU₁V_U₁ iU_U₁ hiU_U₁
      iUV_U₁V hiUV_U₁V pUV_U Q_b.hπUV
      (by funext i; change pU₁V_U₁ (iUV_U₁V i) = iU_U₁ (pUV_U i); dsimp only [pU₁V_U₁, iUV_U₁V, iU_U₁, pUV_U]; exact Fin.addCases_left i)
    have hR_qis : (KComplex.fibMap
        (pullbackChainMap (f := X'.homOfLE (inf_le_left : U₁ ⊓ V' ≤ U₁)) (sY := U₁.ι ≫ sX')
          (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovU₁V_b CovU₁_b pU₁V_U₁ hpU₁V_U₁)
        (pullbackChainMap (f := X'.homOfLE (inf_le_left : U' ⊓ V' ≤ U')) (sY := U'.ι ≫ sX')
          (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovUV' CovU_b pUV_U Q_b.hπUV)
        hR_sq).IsQuasiIso := by
      let eU₁ : U₁.toScheme ≅ U₁.toScheme := Iso.refl U₁.toScheme
      let eU' := preimageOpensIsoOfLE (le_sup_left : U' ≤ U₁)
      let eU₁V := preimageOpensIsoOfLE (inf_le_left : U₁ ⊓ V' ≤ U₁)
      have hU_cap_U₁V : U' ⊓ (U₁ ⊓ V') = U' ⊓ V' := by
        rw [← inf_assoc, inf_eq_left.mpr (le_sup_left : U' ≤ U₁)]
      let eUV' : ((U₁.ι ⁻¹ᵁ U') ⊓ (U₁.ι ⁻¹ᵁ (U₁ ⊓ V'))).toScheme ≅ (U' ⊓ V').toScheme :=
        IsOpenImmersion.isoOfRangeEq
          (((U₁.ι ⁻¹ᵁ U') ⊓ (U₁.ι ⁻¹ᵁ (U₁ ⊓ V'))).ι ≫ U₁.ι) (U' ⊓ V').ι (by
            have hrange : (((U₁.ι ⁻¹ᵁ U') ⊓ (U₁.ι ⁻¹ᵁ (U₁ ⊓ V'))).ι ≫ U₁.ι).opensRange =
                (U' ⊓ V').ι.opensRange := by
              rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι]
              have hpre : (U₁.ι ⁻¹ᵁ U') ⊓ (U₁.ι ⁻¹ᵁ (U₁ ⊓ V')) = U₁.ι ⁻¹ᵁ (U' ⊓ (U₁ ⊓ V')) := rfl
              rw [hpre, hU_cap_U₁V, Scheme.Hom.image_preimage_eq_opensRange_inf,
                  Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι,
                  inf_eq_right.mpr (inf_le_left.trans le_sup_left)]
            exact (Scheme.Hom.coe_opensRange _).symm.trans
              ((congrArg (fun O : X'.Opens => (O : Set X')) hrange).trans (Scheme.Hom.coe_opensRange _)))
      have heUV'_fac : eUV'.hom ≫ (U' ⊓ V').ι =
          ((U₁.ι ⁻¹ᵁ U') ⊓ (U₁.ι ⁻¹ᵁ (U₁ ⊓ V'))).ι ≫ U₁.ι :=
        IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
      have hj₁_sq : (U₁.ι ⁻¹ᵁ U').ι ≫ eU₁.hom = eU'.hom ≫ X'.homOfLE (le_sup_left : U' ≤ U₁) := by
        simp only [eU₁, Iso.refl_hom, Category.comp_id]
        exact (preimageOpensIsoOfLE_hom_homOfLE _).symm
      have hj₂_sq : U₁.toScheme.homOfLE
            (inf_le_right : (U₁.ι ⁻¹ᵁ U') ⊓ (U₁.ι ⁻¹ᵁ (U₁ ⊓ V')) ≤ U₁.ι ⁻¹ᵁ (U₁ ⊓ V')) ≫ eU₁V.hom =
          eUV'.hom ≫ X'.homOfLE (inf_le_inf_right V' (le_sup_left : U' ≤ U₁)) := by
        rw [← cancel_mono (U₁ ⊓ V').ι, Category.assoc, Category.assoc,
            preimageOpensIsoOfLE_hom_fac, Scheme.homOfLE_ι, heUV'_fac,
            ← Category.assoc, Scheme.homOfLE_ι]
      have hfX_sq : (U₁.ι ⁻¹ᵁ (U₁ ⊓ V')).ι ≫ eU₁.hom =
          eU₁V.hom ≫ X'.homOfLE (inf_le_left : U₁ ⊓ V' ≤ U₁) := by
        simp only [eU₁, Iso.refl_hom, Category.comp_id]
        exact (preimageOpensIsoOfLE_hom_homOfLE _).symm
      have hfU_sq : U₁.toScheme.homOfLE
            (inf_le_left : (U₁.ι ⁻¹ᵁ U') ⊓ (U₁.ι ⁻¹ᵁ (U₁ ⊓ V')) ≤ U₁.ι ⁻¹ᵁ U') ≫ eU'.hom =
          eUV'.hom ≫ X'.homOfLE (inf_le_left : U' ⊓ V' ≤ U') := by
        rw [← cancel_mono U'.ι, Category.assoc, Category.assoc,
            preimageOpensIsoOfLE_hom_fac, Scheme.homOfLE_ι, heUV'_fac,
            ← Category.assoc, Scheme.homOfLE_ι]
      have hρ₁' : ∀ i, (CovU_b.pullbackIso eU').open_ i ≤
          (U₁.ι ⁻¹ᵁ U').ι ⁻¹ᵁ (CovU₁_b.pullbackIso eU₁).open_ (iU_U₁ i) := fun i x hx => by
        change eU₁.hom ((U₁.ι ⁻¹ᵁ U').ι x) ∈ CovU₁_b.open_ (iU_U₁ i)
        rw [← Scheme.Hom.comp_apply, hj₁_sq, Scheme.Hom.comp_apply]; exact hiU_U₁ i hx
      have hρ₂' : ∀ i, (CovUV'.pullbackIso eUV').open_ i ≤
          (U₁.toScheme.homOfLE inf_le_right) ⁻¹ᵁ
            (CovU₁V_b.pullbackIso eU₁V).open_ (iUV_U₁V i) := fun i x hx => by
        change eU₁V.hom (U₁.toScheme.homOfLE inf_le_right x) ∈ CovU₁V_b.open_ (iUV_U₁V i)
        rw [← Scheme.Hom.comp_apply, hj₂_sq, Scheme.Hom.comp_apply]; exact hiUV_U₁V i hx
      have hπX' : ∀ i, (CovU₁V_b.pullbackIso eU₁V).open_ i ≤
          (U₁.ι ⁻¹ᵁ (U₁ ⊓ V')).ι ⁻¹ᵁ (CovU₁_b.pullbackIso eU₁).open_ (pU₁V_U₁ i) := fun i x hx => by
        change eU₁.hom ((U₁.ι ⁻¹ᵁ (U₁ ⊓ V')).ι x) ∈ CovU₁_b.open_ (pU₁V_U₁ i)
        rw [← Scheme.Hom.comp_apply, hfX_sq, Scheme.Hom.comp_apply]; exact hpU₁V_U₁ i hx
      have hπU' : ∀ i, (CovUV'.pullbackIso eUV').open_ i ≤
          (U₁.toScheme.homOfLE inf_le_left) ⁻¹ᵁ
            (CovU_b.pullbackIso eU').open_ (pUV_U i) := fun i x hx => by
        change eU'.hom (U₁.toScheme.homOfLE inf_le_left x) ∈ CovU_b.open_ (pUV_U i)
        rw [← Scheme.Hom.comp_apply, hfU_sq, Scheme.Hom.comp_apply]; exact Q_b.hπUV i hx
      let Q_R : ExcisionCoverQuad (U₁.ι ⁻¹ᵁ U') (U₁.ι ⁻¹ᵁ (U₁ ⊓ V')) :=
        { CovX := CovU₁_b.pullbackIso eU₁
          CovU := CovU_b.pullbackIso eU'
          CovV := CovU₁V_b.pullbackIso eU₁V
          CovUV := CovUV'.pullbackIso eUV'
          ρX := iU_U₁, hρX := hρ₁', ρV := iUV_U₁V, hρV := hρ₂'
          πV := pU₁V_U₁, hπV := hπX', πUV := pUV_U, hπUV := hπU'
          hidx := by funext i; change pU₁V_U₁ (iUV_U₁V i) = iU_U₁ (pUV_U i); dsimp only [pU₁V_U₁, iUV_U₁V, iU_U₁, pUV_U]; exact Fin.addCases_left i }
      rw [fibMap_isQuasiIso_iff_of_isos
        (sX₁ := U₁.ι ≫ sX') (sU₁ := U'.ι ≫ sX') (sX₂ := (U₁ ⊓ V').ι ≫ sX') (sU₂ := (U' ⊓ V').ι ≫ sX')
        (sX₁' := U₁.ι ≫ sX') (sU₁' := (U₁.ι ⁻¹ᵁ U').ι ≫ U₁.ι ≫ sX')
        (sX₂' := (U₁.ι ⁻¹ᵁ (U₁ ⊓ V')).ι ≫ U₁.ι ≫ sX')
        (sU₂' := ((U₁.ι ⁻¹ᵁ U') ⊓ (U₁.ι ⁻¹ᵁ (U₁ ⊓ V'))).ι ≫ U₁.ι ≫ sX')
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) (by rw [← Category.assoc, Scheme.homOfLE_ι])
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) (by rw [← Category.assoc, Scheme.homOfLE_ι])
        (by rw [← cancel_mono U₁.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
            Scheme.homOfLE_ι, Scheme.homOfLE_ι, Scheme.homOfLE_ι])
        rfl (by rw [← Category.assoc, Scheme.homOfLE_ι]) rfl (by rw [← Category.assoc, Scheme.homOfLE_ι])
        (by simp only [Scheme.homOfLE_ι])
        eU₁ eU' eU₁V eUV' (Category.id_comp _)
        (by rw [← Category.assoc, preimageOpensIsoOfLE_hom_fac, Category.assoc])
        (by rw [← Category.assoc, preimageOpensIsoOfLE_hom_fac, Category.assoc])
        (by rw [← Category.assoc, heUV'_fac, Category.assoc])
        hj₁_sq hj₂_sq hfX_sq hfU_sq
        CovU₁_b CovU_b CovU₁V_b CovUV' iU_U₁ hiU_U₁ iUV_U₁V hiUV_U₁V pU₁V_U₁ hpU₁V_U₁ pUV_U Q_b.hπUV
        (by funext i; change pU₁V_U₁ (iUV_U₁V i) = iU_U₁ (pUV_U i); dsimp only [pU₁V_U₁, iUV_U₁V, iU_U₁, pUV_U]; exact Fin.addCases_left i)
        hρ₁' hρ₂' hπX' hπU']
      -- Apply `isQuasiIso_of_le` with affine `W₁ := U₁.ι ⁻¹ᵁ W`!
      let W₁ : U₁.toScheme.Opens := U₁.ι ⁻¹ᵁ W
      have hW₁_le : W₁ ≤ U₁.ι ⁻¹ᵁ (U₁ ⊓ V') := fun x hx => ⟨x.2, hW_le hx⟩
      have hW₁_sup : (U₁.ι ⁻¹ᵁ U') ⊔ W₁ = ⊤ := by
        apply Opens.ext; ext x
        change x.1 ∈ U' ∨ x.1 ∈ W ↔ True
        exact ⟨fun _ => trivial, fun _ => x.2⟩
      have hW₁_aff : IsAffineOpen W₁ := by
        rw [← U₁.ι.isAffineOpen_iff_of_isOpenImmersion,
            Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
            inf_eq_right.mpr (le_sup_right : W ≤ U₁)]
        exact hW_aff
      have hW₂_sup : ((U₁.ι ⁻¹ᵁ (U₁ ⊓ V')).ι ⁻¹ᵁ (U₁.ι ⁻¹ᵁ U')) ⊔
          ((U₁.ι ⁻¹ᵁ (U₁ ⊓ V')).ι ⁻¹ᵁ W₁) = ⊤ := by
        apply Opens.ext; ext x
        change x.1.1 ∈ U' ∨ x.1.1 ∈ W ↔ True
        exact ⟨fun _ => trivial, fun _ => x.1.2⟩
      have hW₂_aff : IsAffineOpen ((U₁.ι ⁻¹ᵁ (U₁ ⊓ V')).ι ⁻¹ᵁ W₁) := by
        rw [← (U₁.ι ⁻¹ᵁ (U₁ ⊓ V')).ι.isAffineOpen_iff_of_isOpenImmersion,
            Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
            inf_eq_right.mpr hW₁_le]
        exact hW₁_aff
      exact ExcisionCoverQuad.isQuasiIso_of_le (U₁.ι ≫ sX') hW₁_le hW₁_sup
        (FinAffineCover.ofIsAffineOpen hW₁_aff)
        (fun Q₁ => ExcisionCoverQuad.isQuasiIso_of_isAffineOpen (U₁.ι ≫ sX') hW₁_aff hW₁_sup Q₁)
        (fun Q₂ => ExcisionCoverQuad.isQuasiIso_of_isAffineOpen _ hW₂_aff hW₂_sup Q₂)
        Q_R
    -- Step C: Combine `hL_qis` and `hR_qis` via `fibComp_five_lemma_7`!
    have hcomp_X :
        (pullbackChainMap (f := X'.homOfLE (le_sup_left : U' ≤ U₁)) (sY := U₁.ι ≫ sX')
          (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovU_b CovU₁_b iU_U₁ hiU_U₁).comp
        (pullbackChainMap (f := U₁.ι) (sY := sX') rfl CovU₁_b CovX_b iU₁_X hiU₁_X) =
        pullbackChainMap (f := U'.ι) (sY := sX') rfl CovU_b CovX_b Q_b.ρX Q_b.hρX := by
      have h1 := pullbackChainMap_comp
        (sX := U'.ι ≫ sX') (sY := U₁.ι ≫ sX') (sZ := sX')
        (f := X'.homOfLE (le_sup_left : U' ≤ U₁)) (g := U₁.ι)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) rfl CovU_b CovU₁_b CovX_b iU_U₁ hiU_U₁ iU₁_X hiU₁_X
      have heq : X'.homOfLE (le_sup_left : U' ≤ U₁) ≫ U₁.ι = U'.ι := Scheme.homOfLE_ι X' _
      have haux : ∀ (f : U'.toScheme ⟶ X') (hf : f = U'.ι) (hfs : f ≫ sX' = U'.ι ≫ sX')
          (hp : ∀ t, CovU_b.open_ t ≤ f ⁻¹ᵁ CovX_b.open_ (Q_b.ρX t)),
          pullbackChainMap hfs CovU_b CovX_b Q_b.ρX hp =
          pullbackChainMap (f := U'.ι) (sY := sX') rfl CovU_b CovX_b Q_b.ρX Q_b.hρX := by
        intro f hf hfs hp; subst hf; rfl
      exact h1.trans (haux _ heq _ _)
    have hcomp_V :
        (pullbackChainMap (f := X'.homOfLE (inf_le_inf_right V' (le_sup_left : U' ≤ U₁)))
          (sY := (U₁ ⊓ V').ι ≫ sX') (by rw [← Category.assoc, Scheme.homOfLE_ι])
          CovUV' CovU₁V_b iUV_U₁V hiUV_U₁V).comp
        (pullbackChainMap (f := X'.homOfLE (inf_le_right : U₁ ⊓ V' ≤ V')) (sY := V'.ι ≫ sX')
          (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovU₁V_b CovV_b iU₁V_V hiU₁V_V) =
        pullbackChainMap (f := X'.homOfLE (inf_le_right : U' ⊓ V' ≤ V')) (sY := V'.ι ≫ sX')
          (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovUV' CovV_b Q_b.ρV Q_b.hρV := by
      have h1 := pullbackChainMap_comp
        (sX := (U' ⊓ V').ι ≫ sX') (sY := (U₁ ⊓ V').ι ≫ sX') (sZ := V'.ι ≫ sX')
        (f := X'.homOfLE (inf_le_inf_right V' (le_sup_left : U' ≤ U₁)))
        (g := X'.homOfLE (inf_le_right : U₁ ⊓ V' ≤ V'))
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) (by rw [← Category.assoc, Scheme.homOfLE_ι])
        CovUV' CovU₁V_b CovV_b iUV_U₁V hiUV_U₁V iU₁V_V hiU₁V_V
      have heq : X'.homOfLE (inf_le_inf_right V' (le_sup_left : U' ≤ U₁)) ≫
          X'.homOfLE (inf_le_right : U₁ ⊓ V' ≤ V') = X'.homOfLE (inf_le_right : U' ⊓ V' ≤ V') := by
        rw [← cancel_mono V'.ι, Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
      have haux : ∀ (f : (U' ⊓ V').toScheme ⟶ V'.toScheme)
          (hf : f = X'.homOfLE (inf_le_right : U' ⊓ V' ≤ V'))
          (hfs : f ≫ V'.ι ≫ sX' = (U' ⊓ V').ι ≫ sX')
          (hp : ∀ i, CovUV'.open_ i ≤ f ⁻¹ᵁ CovV_b.open_ (Q_b.ρV i)),
          pullbackChainMap hfs CovUV' CovV_b Q_b.ρV hp =
          pullbackChainMap (f := X'.homOfLE (inf_le_right : U' ⊓ V' ≤ V')) (sY := V'.ι ≫ sX')
            (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovUV' CovV_b Q_b.ρV Q_b.hρV := by
        intro f hf hfs hp; subst hf; rfl
      exact h1.trans (haux _ heq _ _)
    have h5 := fibComp_five_lemma_7
      (pullbackChainMap (f := V'.ι) (sY := sX') rfl CovV_b CovX_b pV_X Q_b.hπV)
      (pullbackChainMap (f := X'.homOfLE (inf_le_left : U₁ ⊓ V' ≤ U₁)) (sY := U₁.ι ≫ sX')
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovU₁V_b CovU₁_b pU₁V_U₁ hpU₁V_U₁)
      (pullbackChainMap (f := X'.homOfLE (inf_le_left : U' ⊓ V' ≤ U')) (sY := U'.ι ≫ sX')
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovUV' CovU_b pUV_U Q_b.hπUV)
      (Q_L.comm_sq sX') hR_sq hL_qis hR_qis
    -- Transport `h5` along `hcomp_X` and `hcomp_V` to `Q_b.map sX'`!
    have htr : ∀ {A₁ C₁ A₂ C₂ : KComplex.{u, u} K}
        {φ₁ φ₁' : KChainMap A₁ C₁} {φ₂ φ₂' : KChainMap A₂ C₂}
        (e1 : φ₁ = φ₁') (e2 : φ₂ = φ₂')
        (pA : KChainMap A₁ A₂) (pC : KChainMap C₁ C₂)
        (hsq₁ : φ₂.comp pA = pC.comp φ₁) (hsq₂ : φ₂'.comp pA = pC.comp φ₁'),
        (KComplex.fibMap pA pC hsq₁).IsQuasiIso → (KComplex.fibMap pA pC hsq₂).IsQuasiIso := by
      intro A₁ C₁ A₂ C₂ φ₁ φ₁' φ₂ φ₂' e1 e2 pA pC hsq₁ hsq₂ hq
      subst e1; subst e2; exact hq
    exact htr hcomp_X hcomp_V _ _ _ _ h5

/-! ### Public Excision, Supported Mayer–Vietoris, and Local-to-Global Vanishing -/

end ExcisionQiProof

end HodgeComputer.CechDeRham

end

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham

universe u

theorem solution {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {U V : X.Opens} (hUV : U ⊔ V = ⊤)
    (Q : ExcisionCoverQuad U V) : (Q.map sX).IsQuasiIso :=
  HodgeComputer.CechDeRham.ExcisionCoverQuad.isQuasiIso_of_sup_eq_top sX hUV Q
