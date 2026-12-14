-- Prove2me | solution 1 for TransvCZAlmostGood.proposition_5_5
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:43:41.332513+00:00
-- url     : https://prove2.me/submissions/72a0217c-57af-42ab-bb30-2c9ad9454897

import Mathlib
import Definitions.hex_ac.hex_c7.Def_TransvCZAlmostGood_Covering

open TransvCZAlmostGood

namespace P2M_5edad6aa

open Classical

section General
variable {V : Type} [PartialOrder V]

lemma top_mem_back (σ : SD V) (p q : ℕ) (hc : σ.1.card = p + q + 1) :
    carrier σ ∈ backFace σ.1 p := by
  simp only [backFace, Finset.mem_filter]
  refine ⟨carrier_mem σ, ?_⟩
  unfold vrank
  have : σ.1.filter (· < carrier σ) = σ.1.erase (carrier σ) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hy, hlt⟩; exact ⟨hlt.ne, hy⟩
    · rintro ⟨hne, hy⟩; exact ⟨hy, lt_of_le_of_ne (le_carrier σ hy) hne⟩
  rw [this, Finset.card_erase_of_mem (carrier_mem σ)]
  omega

lemma carrier_eq_of_back (σ ρ : SD V) (p q : ℕ) (hc : σ.1.card = p + q + 1)
    (hb : backFace σ.1 p = ρ.1) : carrier σ = carrier ρ := by
  have h1 : carrier σ ∈ ρ.1 := hb ▸ top_mem_back σ p q hc
  have h2 : ρ.1 ⊆ σ.1 := hb ▸ Finset.filter_subset _ _
  exact le_antisymm (le_carrier ρ h1) (le_carrier σ (h2 (carrier_mem ρ)))

end General

section Cov
variable {Xt X : Type} [PartialOrder Xt] [PartialOrder X] [Fintype Xt] [CellPoset Xt]
  [Fintype X] [CellPoset X] {P : Xt → X}

lemma inj_below (hP : IsCovering P) {a b c : Xt} (hb : b ≤ a) (hc : c ≤ a) (h : P b = P c) :
    b = c :=
  le_antisymm (hP.reflect a b c hb hc h.le) (hP.reflect a c b hc hb h.ge)

lemma inj_chain (hP : IsCovering P) (s : Finset Xt) (hs : IsChain (· ≤ ·) (s : Set Xt)) {b c : Xt}
    (hb : b ∈ s) (hc : c ∈ s) (h : P b = P c) : b = c := by
  by_cases hbc : b = c
  · exact hbc
  · rcases hs hb hc hbc with h1 | h1
    · exact inj_below hP h1 le_rfl h
    · exact inj_below hP le_rfl h1 h

lemma lt_iff_chain (hP : IsCovering P) (s : Finset Xt) (hs : IsChain (· ≤ ·) (s : Set Xt))
    {b c : Xt} (hb : b ∈ s) (hc : c ∈ s) : P b < P c ↔ b < c := by
  constructor
  · intro h
    have hne : b ≠ c := fun e => by rw [e] at h; exact lt_irrefl _ h
    rcases hs hb hc hne with h1 | h1
    · exact lt_of_le_of_ne h1 hne
    · exact absurd (lt_of_lt_of_le h (hP.mono h1)) (lt_irrefl _)
  · intro h
    exact lt_of_le_of_ne (hP.mono h.le) (fun e => h.ne (inj_chain hP s hs hb hc e))

lemma vrank_image (hP : IsCovering P) (s : Finset Xt) (hs : IsChain (· ≤ ·) (s : Set Xt))
    {v : Xt} (hv : v ∈ s) : vrank (s.image P) (P v) = vrank s v := by
  unfold vrank
  have : (s.image P).filter (· < P v) = (s.filter (· < v)).image P := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hlt⟩
      exact ⟨w, ⟨hw, (lt_iff_chain hP s hs hw hv).1 hlt⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hlt⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, (lt_iff_chain hP s hs hw hv).2 hlt⟩
  rw [this, Finset.card_image_of_injOn]
  intro b hb c hc h
  exact inj_chain hP s hs (Finset.mem_filter.1 hb).1 (Finset.mem_filter.1 hc).1 h

lemma frontFace_image (hP : IsCovering P) (s : Finset Xt) (hs : IsChain (· ≤ ·) (s : Set Xt))
    (p : ℕ) : frontFace (s.image P) p = (frontFace s p).image P := by
  ext y
  simp only [frontFace, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hr⟩
    rw [vrank_image hP s hs hw] at hr
    exact ⟨w, ⟨hw, hr⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hr⟩, rfl⟩
    exact ⟨⟨w, hw, rfl⟩, by rw [vrank_image hP s hs hw]; exact hr⟩

lemma backFace_image (hP : IsCovering P) (s : Finset Xt) (hs : IsChain (· ≤ ·) (s : Set Xt))
    (p : ℕ) : backFace (s.image P) p = (backFace s p).image P := by
  ext y
  simp only [backFace, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hr⟩
    rw [vrank_image hP s hs hw] at hr
    exact ⟨w, ⟨hw, hr⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hr⟩, rfl⟩
    exact ⟨⟨w, hw, rfl⟩, by rw [vrank_image hP s hs hw]; exact hr⟩

lemma card_image_chain (hP : IsCovering P) (s : Finset Xt) (hs : IsChain (· ≤ ·) (s : Set Xt)) :
    (s.image P).card = s.card :=
  Finset.card_image_of_injOn (fun _ hb _ hc h => inj_chain hP s hs hb hc h)

lemma carrier_sdMap (hP : IsCovering P) (ρ : SD Xt) :
    carrier (sdMap P hP.mono ρ) = P (carrier ρ) := by
  apply le_antisymm
  · have hm : carrier (sdMap P hP.mono ρ) ∈ ρ.1.image P := carrier_mem (sdMap P hP.mono ρ)
    obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 hm
    rw [← hbe]
    exact hP.mono (le_carrier ρ hb)
  · exact le_carrier (sdMap P hP.mono ρ) (Finset.mem_image_of_mem P (carrier_mem ρ))

lemma eq_of_image_eq (hP : IsCovering P) {a : Xt} {s t : Finset Xt} (hs : ∀ b ∈ s, b ≤ a)
    (ht : ∀ b ∈ t, b ≤ a) (h : s.image P = t.image P) : s = t := by
  ext b
  constructor
  · intro hb
    have : P b ∈ t.image P := h ▸ Finset.mem_image_of_mem P hb
    obtain ⟨c, hc, hcb⟩ := Finset.mem_image.1 this
    rw [inj_below hP (hs b hb) (ht c hc) hcb.symm]; exact hc
  · intro hb
    have : P b ∈ s.image P := h.symm ▸ Finset.mem_image_of_mem P hb
    obtain ⟨c, hc, hcb⟩ := Finset.mem_image.1 this
    rw [inj_below hP (ht b hb) (hs c hc) hcb.symm]; exact hc

lemma lift_exists (hP : IsCovering P) (ρ : SD Xt) (σ' : SD X) (p q : ℕ)
    (hc : σ'.1.card = p + q + 1) (hb : backFace σ'.1 p = (sdMap P hP.mono ρ).1) :
    ∃ σ : SD Xt, σ.1.card = p + q + 1 ∧ backFace σ.1 p = ρ.1 ∧ sdMap P hP.mono σ = σ' := by
  set a := carrier ρ with ha
  have hcar : carrier σ' = P a := by
    rw [carrier_eq_of_back σ' (sdMap P hP.mono ρ) p q hc hb, carrier_sdMap hP]
  have hle : ∀ τ ∈ σ'.1, τ ≤ P a := fun τ hτ => hcar ▸ le_carrier σ' hτ
  set S : Finset Xt := Finset.univ.filter (fun b => b ≤ a ∧ P b ∈ σ'.1) with hSdef
  have hmemS : ∀ b, b ∈ S ↔ b ≤ a ∧ P b ∈ σ'.1 := by
    intro b; simp [hSdef]
  have himg : S.image P = σ'.1 := by
    ext τ
    simp only [Finset.mem_image, hmemS]
    constructor
    · rintro ⟨b, ⟨_, hb⟩, rfl⟩; exact hb
    · intro hτ
      obtain ⟨b, hb, hPb⟩ := hP.lift_below a τ (hle τ hτ)
      exact ⟨b, ⟨hb, hPb ▸ hτ⟩, hPb⟩
  have hchain : IsChain (· ≤ ·) (S : Set Xt) := by
    intro b hb c hc hbc
    have hb' := (hmemS b).1 hb
    have hc' := (hmemS c).1 hc
    rcases σ'.2.2 hb'.2 hc'.2 (fun e => hbc (inj_below hP hb'.1 hc'.1 e)) with h | h
    · exact Or.inl (hP.reflect a b c hb'.1 hc'.1 h)
    · exact Or.inr (hP.reflect a c b hc'.1 hb'.1 h)
  have hne : S.Nonempty := by
    obtain ⟨τ, hτ⟩ := σ'.2.1
    rw [← himg] at hτ
    obtain ⟨b, hb, _⟩ := Finset.mem_image.1 hτ
    exact ⟨b, hb⟩
  let σ : SD Xt := ⟨S, hne, hchain⟩
  have hsd : sdMap P hP.mono σ = σ' := Subtype.ext himg
  refine ⟨σ, ?_, ?_, hsd⟩
  · rw [← hc, ← himg]; exact (card_image_chain hP S hchain).symm
  · apply eq_of_image_eq hP (a := a)
    · intro b hb; exact ((hmemS b).1 (Finset.filter_subset _ _ hb)).1
    · intro b hb; exact le_carrier ρ hb
    · rw [← backFace_image hP S hchain, himg, hb]; rfl

lemma lift_unique (hP : IsCovering P) (ρ σ₁ σ₂ : SD Xt) (p q : ℕ)
    (hc₁ : σ₁.1.card = p + q + 1) (hc₂ : σ₂.1.card = p + q + 1)
    (hb₁ : backFace σ₁.1 p = ρ.1) (hb₂ : backFace σ₂.1 p = ρ.1)
    (h : sdMap P hP.mono σ₁ = sdMap P hP.mono σ₂) : σ₁ = σ₂ := by
  apply Subtype.ext
  apply eq_of_image_eq hP (a := carrier ρ)
  · intro b hb; rw [← carrier_eq_of_back σ₁ ρ p q hc₁ hb₁]; exact le_carrier σ₁ hb
  · intro b hb; rw [← carrier_eq_of_back σ₂ ρ p q hc₂ hb₂]; exact le_carrier σ₂ hb
  · exact congrArg Subtype.val h

end Cov


section Front
variable {V : Type} [PartialOrder V]

lemma front_mem_faces (σ : SD V) (p : ℕ) : frontFace σ.1 p ∈ (sdOSC V).faces := by
  refine ⟨?_, σ.2.2.mono (by exact_mod_cast Finset.filter_subset _ _)⟩
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image σ.1 (vrank σ.1) σ.2.1
  refine ⟨v, ?_⟩
  simp only [frontFace, Finset.mem_filter]
  refine ⟨hv, ?_⟩
  have h0 : vrank σ.1 v = 0 := by
    unfold vrank
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw hwv
    have hlt : vrank σ.1 w < vrank σ.1 v := by
      unfold vrank
      apply Finset.card_lt_card
      refine ⟨fun u hu => ?_, fun hsub => ?_⟩
      · simp only [Finset.mem_filter] at hu ⊢
        exact ⟨hu.1, lt_trans hu.2 hwv⟩
      · have := hsub (Finset.mem_filter.2 ⟨hw, hwv⟩)
        exact lt_irrefl _ (Finset.mem_filter.1 this).2
    exact absurd (hmin w hw) (not_le.2 hlt)
  omega

end Front

section Coef
variable {Xt X : Type} [PartialOrder Xt] [PartialOrder X] [Fintype Xt] [CellPoset Xt]
  [Fintype X] [CellPoset X] {P : Xt → X} {K : Type} [Field K]

lemma coef_C1 (hP : IsCovering P) (A : (SD X → K) →ₗ[K] (X → K))
    (At : (SD Xt → K) →ₗ[K] (Xt → K)) (hcomp : CompatibleApprox P hP.mono A At)
    (ρ : SD Xt) (σ : X) :
    ∑ b ∈ Finset.univ.filter (fun b => P b = σ), Acoef At ρ b = Acoef A (sdMap P hP.mono ρ) σ := by
  have h := congrArg (fun f => f (Pi.single ρ 1) σ) hcomp.1
  simp only [LinearMap.comp_apply] at h
  have hpush : pushChain K (sdMap P hP.mono) (Pi.single ρ (1 : K)) =
      Pi.single (sdMap P hP.mono ρ) 1 := by
    funext ρ'
    simp only [pushChain, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.proj_apply,
      Pi.single_apply]
    rw [Finset.sum_ite_eq' (Finset.univ.filter fun b => sdMap P hP.mono b = ρ') ρ]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : sdMap P hP.mono ρ = ρ'
    · rw [if_pos h1, if_pos h1.symm]
    · rw [if_neg h1, if_neg (fun e => h1 e.symm)]
  rw [hpush] at h
  simp only [pushChain, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.proj_apply] at h
  exact h

lemma coef_C2 (hP : IsCovering P) (A : (SD X → K) →ₗ[K] (X → K))
    (At : (SD Xt → K) →ₗ[K] (Xt → K)) (hcomp : CompatibleApprox P hP.mono A At)
    (ρ : SD X) (σ : Xt) :
    ∑ b ∈ Finset.univ.filter (fun b => sdMap P hP.mono b = ρ), Acoef At b σ =
      Acoef A ρ (P σ) := by
  have h := congrArg (fun f => f (Pi.single ρ 1) σ) hcomp.2
  simp only [LinearMap.comp_apply] at h
  have htr : transferChain K (sdMap P hP.mono) (Pi.single ρ (1 : K)) =
      ∑ b ∈ Finset.univ.filter (fun b => sdMap P hP.mono b = ρ), Pi.single b 1 := by
    funext ρ'
    simp only [transferChain, LinearMap.pi_apply, LinearMap.proj_apply, Finset.sum_apply,
      Pi.single_apply]
    rw [Finset.sum_ite_eq (Finset.univ.filter fun b => sdMap P hP.mono b = ρ) ρ']
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [htr, map_sum] at h
  simp only [transferChain, LinearMap.pi_apply, LinearMap.proj_apply, Finset.sum_apply] at h
  exact h

end Coef

section Gen
variable {V : Type} [PartialOrder V] [Fintype V] [CellPoset V] {K : Type} [Field K]

noncomputable def frontSD (σ : SD V) (p : ℕ) : SD V := ⟨frontFace σ.1 p, front_mem_faces σ p⟩

lemma frontSD_le (σ : SD V) (p : ℕ) : frontSD σ p ≤ σ := Finset.filter_subset _ _

noncomputable def gm (G : PSheaf K V) {b : V} (g : G.obj b) (c : V) : G.obj c :=
  if h : b ≤ c then G.map h g else 0

lemma gm_eq (G : PSheaf K V) {b c : V} (g : G.obj b) (h : b ≤ c) : gm G g c = G.map h g := by
  unfold gm; rw [dif_pos h]

lemma capGen (p q : ℕ) (F G : PSheaf K V) (a : Cochain (sdSheaf F))
    (y : Chain (sdSheaf (F.tensor G))) (ρ : SD V) {b : V} (g : G.obj b)
    (h1 : b ≤ carrier ρ) :
    simpCap (sdOSC V) p q (sdSheaf F) (sdSheaf G) a y ρ (G.map h1 g) =
      ∑ σ : SD V, if σ.1.card = p + q + 1 ∧ backFace σ.1 p = ρ.1 then
        y σ (F.map (carrier_monotone (frontSD_le σ p)) (a (frontSD σ p)) ⊗ₜ[K]
          gm G g (carrier σ))
      else 0 := by
  unfold simpCap
  refine (LinearMap.sum_apply _ _ _).trans ?_
  apply Finset.sum_congr rfl
  intro σ _
  beta_reduce
  by_cases hσ : σ.1.card = p + q + 1 ∧ backFace σ.1 p = ρ.1
  · have hle : b ≤ carrier σ := h1.trans (le_of_eq (carrier_eq_of_back σ ρ p q hσ.1 hσ.2).symm)
    have hρσ : carrier ρ ≤ carrier σ := le_of_eq (carrier_eq_of_back σ ρ p q hσ.1 hσ.2).symm
    simp only [hσ, front_mem_faces σ p, and_self, ↓reduceDIte, ↓reduceIte]
    rw [gm_eq G g hle, show G.map hle g = G.map hρσ (G.map h1 g) by
      rw [← LinearMap.comp_apply, ← G.map_comp]]
    rfl
  · simp only [hσ, ↓reduceDIte, ↓reduceIte]
    rfl

lemma SA (A : (SD V → K) →ₗ[K] (V → K)) (G : PSheaf K V) (z : Chain (sdSheaf G)) (σ : V)
    (g : G.obj σ) :
    sheafApprox A G z σ g =
      ∑ ρ : SD V, if h : σ ≤ carrier ρ then Acoef A ρ σ * z ρ (G.map h g) else 0 := by
  simp only [sheafApprox, LinearMap.pi_apply, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro ρ _
  by_cases h : σ ≤ carrier ρ <;> simp only [h, ↓reduceDIte] <;> rfl

lemma SS (F : PSheaf K V) (x : Chain F) (ρ : SD V) :
    sheafSubdiv F x ρ = if dim ρ = dim (carrier ρ) then x (carrier ρ) else 0 := by
  simp only [sheafSubdiv, LinearMap.pi_apply]
  by_cases h : dim ρ = dim (carrier ρ) <;> simp only [h, ↓reduceIte] <;> rfl

noncomputable def vc (F : PSheaf K V) (α : Cochain F) (c : V) (σ : V) : F.obj c :=
  if h : σ ≤ c then F.map h (α σ) else 0

noncomputable def W (A : (SD V → K) →ₗ[K] (V → K)) (F : PSheaf K V) (α : Cochain F)
    (τ : SD V) (c : V) : F.obj c :=
  ∑ σ : V, Acoef A τ σ • vc F α c σ

lemma TL (A : (SD V → K) →ₗ[K] (V → K)) (F G : PSheaf K V) (α : Cochain F)
    (x : Chain (F.tensor G)) (τ : SD V) {b : V} (g : G.obj b) {c c' : V} (e : c = c') :
    x c (W A F α τ c ⊗ₜ[K] gm G g c) = x c' (W A F α τ c' ⊗ₜ[K] gm G g c') := by
  subst e; rfl

lemma acoef_zero {A : (SD V → K) →ₗ[K] (V → K)} (hA : IsApproxInverse A) {τ : SD V} {σ : V}
    (h : ¬ σ ≤ carrier τ) : Acoef A τ σ = 0 := by
  by_contra hne
  exact h (hA.carrier_cond τ σ hne).1

lemma N1 {A : (SD V → K) →ₗ[K] (V → K)} (hA : IsApproxInverse A) (F : PSheaf K V)
    (α : Cochain F) (τ : SD V) (c : V) (h : carrier τ ≤ c) :
    F.map h (sheafApproxCo A F α τ) = W A F α τ c := by
  simp only [sheafApproxCo, LinearMap.pi_apply, LinearMap.sum_apply, W]
  erw [map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h' : σ ≤ carrier τ
  · simp only [h', ↓reduceDIte]
    unfold vc
    rw [dif_pos (h'.trans h)]
    show F.map h (Acoef A τ σ • F.map h' (α σ)) = _
    rw [map_smul, ← LinearMap.comp_apply, ← F.map_comp]
  · simp only [h', ↓reduceDIte]
    rw [acoef_zero hA h', zero_smul]
    exact map_zero _

end Gen

section N2sec
variable {Xt X : Type} [PartialOrder Xt] [PartialOrder X] [Fintype Xt] [CellPoset Xt]
  [Fintype X] [CellPoset X] {P : Xt → X} {K : Type} [Field K]

lemma W_lift (hP : IsCovering P) {A : (SD X → K) →ₗ[K] (X → K)}
    {At : (SD Xt → K) →ₗ[K] (Xt → K)} (hcomp : CompatibleApprox P hP.mono A At)
    (F : PSheaf K X) (α : Cochain F) (τ : SD Xt) (c : X) :
    W A F α (sdMap P hP.mono τ) c = ∑ σ : Xt, Acoef At τ σ • vc F α c (P σ) := by
  unfold W
  rw [← Finset.sum_fiberwise Finset.univ P (fun σ => Acoef At τ σ • vc F α c (P σ))]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← coef_C1 hP A At hcomp τ σ, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro b hb
  rw [(Finset.mem_filter.1 hb).2]

lemma N2 (hP : IsCovering P) {A : (SD X → K) →ₗ[K] (X → K)}
    {At : (SD Xt → K) →ₗ[K] (Xt → K)} (hAt : IsApproxInverse At)
    (hcomp : CompatibleApprox P hP.mono A At) (F : PSheaf K X) (α : Cochain F)
    (τ : SD Xt) (c : X) (h : P (carrier τ) ≤ c) :
    F.map h (sheafApproxCo At (F.pullback P hP.mono) (pullCochain P hP.mono F α) τ) =
      W A F α (sdMap P hP.mono τ) c := by
  rw [W_lift hP hcomp F α τ c]
  simp only [sheafApproxCo, LinearMap.pi_apply, LinearMap.sum_apply]
  erw [map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h' : σ ≤ carrier τ
  · simp only [h', ↓reduceDIte]
    unfold vc
    rw [dif_pos ((hP.mono h').trans h)]
    show F.map h (Acoef At τ σ • F.map (hP.mono h') (α (P σ))) = _
    rw [map_smul, ← LinearMap.comp_apply, ← F.map_comp]
  · simp only [h', ↓reduceDIte]
    rw [acoef_zero hAt h', zero_smul]
    exact map_zero _

lemma N2' (hP : IsCovering P) {A : (SD X → K) →ₗ[K] (X → K)}
    {At : (SD Xt → K) →ₗ[K] (Xt → K)} (hAt : IsApproxInverse At)
    (hcomp : CompatibleApprox P hP.mono A At) (F : PSheaf K X) (α : Cochain F)
    (τ : SD Xt) (c : Xt) (h : carrier τ ≤ c) :
    (F.pullback P hP.mono).map h
        (sheafApproxCo At (F.pullback P hP.mono) (pullCochain P hP.mono F α) τ) =
      W A F α (sdMap P hP.mono τ) (P c) :=
  N2 hP hAt hcomp F α τ (P c) (hP.mono h)

end N2sec

section Main
variable {Xt X : Type} [PartialOrder Xt] [PartialOrder X] [Fintype Xt] [CellPoset Xt]
  [Fintype X] [CellPoset X] {P : Xt → X} {K : Type} [Field K]

lemma dim_sdMap (hP : IsCovering P) (σ : SD Xt) : dim (sdMap P hP.mono σ) = dim σ := by
  show (σ.1.image P).card - 1 = σ.1.card - 1
  rw [card_image_chain hP σ.1 σ.2.2]

lemma SS_t (hP : IsCovering P) (F G : PSheaf K X) (x : Chain (F.tensor G)) (σ : SD Xt) :
    sheafSubdiv ((F.pullback P hP.mono).tensor (G.pullback P hP.mono))
      (transferSheafChain P hP.mono (F.tensor G) x) σ =
    if dim σ = dim (carrier σ) then x (P (carrier σ)) else 0 :=
  SS _ _ σ

lemma star (hP : IsCovering P) {A : (SD X → K) →ₗ[K] (X → K)} (hA : IsApproxInverse A)
    {At : (SD Xt → K) →ₗ[K] (Xt → K)} (hAt : IsApproxInverse At)
    (hcomp : CompatibleApprox P hP.mono A At) (F G : PSheaf K X) (p q : ℕ)
    (α : Cochain F) (x : Chain (F.tensor G))
    (ρ : SD Xt) (σ₀ : Xt) (hσ₀ : σ₀ ≤ carrier ρ) (g : G.obj (P σ₀))
    (h1 : P σ₀ ≤ carrier (sdMap P hP.mono ρ)) :
    simpCap (sdOSC X) p q (sdSheaf F) (sdSheaf G) (sheafApproxCo A F α)
        (sheafSubdiv (F.tensor G) x) (sdMap P hP.mono ρ) (G.map h1 g) =
      simpCap (sdOSC Xt) p q (sdSheaf (F.pullback P hP.mono)) (sdSheaf (G.pullback P hP.mono))
        (sheafApproxCo At (F.pullback P hP.mono) (pullCochain P hP.mono F α))
        (sheafSubdiv ((F.pullback P hP.mono).tensor (G.pullback P hP.mono))
          (transferSheafChain P hP.mono (F.tensor G) x)) ρ
        ((G.pullback P hP.mono).map hσ₀ g) := by
  refine (capGen p q F G _ _ (sdMap P hP.mono ρ) g h1).trans ?_
  refine Eq.trans ?_ (capGen p q (F.pullback P hP.mono) (G.pullback P hP.mono) _ _ ρ g hσ₀).symm
  refine (Finset.sum_filter _ _).symm.trans (Eq.trans ?_ (Finset.sum_filter _ _))
  symm
  apply Finset.sum_bij (fun σ' _ => sdMap P hP.mono σ')
  · intro σ' hσ'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ' ⊢
    obtain ⟨hc, hb⟩ := hσ'
    constructor
    · show (σ'.1.image P).card = _
      rw [card_image_chain hP _ σ'.2.2, hc]
    · show backFace (σ'.1.image P) p = ρ.1.image P
      rw [backFace_image hP _ σ'.2.2, hb]
  · intro σ₁ h₁ σ₂ h₂ he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact lift_unique hP ρ σ₁ σ₂ p q h₁.1 h₂.1 h₁.2 h₂.2 he
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    obtain ⟨σ', hc, hb, he⟩ := lift_exists hP ρ σ p q hσ.1 hσ.2
    exact ⟨σ', by simp [hc, hb], he⟩
  · intro σ' hσ'
    beta_reduce
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ'
    obtain ⟨hc, hb⟩ := hσ'
    have hcarρ : carrier σ' = carrier ρ := carrier_eq_of_back σ' ρ p q hc hb
    have hcar : carrier (sdMap P hP.mono σ') = P (carrier σ') := carrier_sdMap hP σ'
    have hfront : frontSD (sdMap P hP.mono σ') p = sdMap P hP.mono (frontSD σ' p) :=
      Subtype.ext (frontFace_image hP σ'.1 σ'.2.2 p)
    have hgm : gm (G.pullback P hP.mono) g (carrier σ') = gm G g (P (carrier σ')) := by
      rw [gm_eq (G.pullback P hP.mono) (b := σ₀) g (hσ₀.trans hcarρ.ge),
        gm_eq G g (hP.mono (hσ₀.trans hcarρ.ge))]
      rfl
    rw [N2' hP hAt hcomp F α, hgm, N1 hA F α, SS, SS_t hP F G x σ']
    have hdc : dim (carrier (sdMap P hP.mono σ')) = dim (carrier σ') := by
      rw [hcar, hP.dim_eq]
    rw [hfront, dim_sdMap hP, hdc]
    by_cases hd : dim σ' = dim (carrier σ')
    · simp only [hd, ↓reduceIte]
      exact (TL A F G α x (sdMap P hP.mono (frontSD σ' p)) g hcar).symm
    · simp only [hd, ↓reduceIte]
      rfl

lemma mainLemma (hP : IsCovering P) {A : (SD X → K) →ₗ[K] (X → K)} (hA : IsApproxInverse A)
    {At : (SD Xt → K) →ₗ[K] (Xt → K)} (hAt : IsApproxInverse At)
    (hcomp : CompatibleApprox P hP.mono A At) (F G : PSheaf K X) (p q : ℕ)
    (α : Cochain F) (x : Chain (F.tensor G)) :
    transferSheafChain P hP.mono G (cellCap A p q F G α x) =
      cellCap At p q (F.pullback P hP.mono) (G.pullback P hP.mono) (pullCochain P hP.mono F α)
        (transferSheafChain P hP.mono (F.tensor G) x) := by
  funext σ₀
  apply LinearMap.ext
  intro g
  show cellCap A p q F G α x (P σ₀) g = cellCap At p q (F.pullback P hP.mono)
    (G.pullback P hP.mono) (pullCochain P hP.mono F α)
    (transferSheafChain P hP.mono (F.tensor G) x) σ₀ g
  unfold cellCap
  refine (SA A G _ (P σ₀) g).trans (Eq.trans ?_ (SA At (G.pullback P hP.mono) _ σ₀ g).symm)
  obtain ⟨w, hw⟩ : ∃ w : SD X → K, ∀ ρ, w ρ = if h : P σ₀ ≤ carrier ρ then
      simpCap (sdOSC X) p q (sdSheaf F) (sdSheaf G) (sheafApproxCo A F α)
        (sheafSubdiv (F.tensor G) x) ρ (G.map h g) else 0 := ⟨_, fun _ => rfl⟩
  calc _ = ∑ ρ : SD X, Acoef A ρ (P σ₀) * w ρ := by
        apply Finset.sum_congr rfl; intro ρ _
        rw [hw]
        by_cases h : P σ₀ ≤ carrier ρ <;> simp only [h, ↓reduceDIte, mul_zero]
    _ = ∑ ρ : SD X, ∑ ρ' ∈ Finset.univ.filter (fun b => sdMap P hP.mono b = ρ),
          Acoef At ρ' σ₀ * w ρ := by
        apply Finset.sum_congr rfl; intro ρ _
        rw [← coef_C2 hP A At hcomp ρ σ₀, Finset.sum_mul]
    _ = ∑ ρ : SD X, ∑ ρ' ∈ Finset.univ.filter (fun b => sdMap P hP.mono b = ρ),
          Acoef At ρ' σ₀ * w (sdMap P hP.mono ρ') := by
        apply Finset.sum_congr rfl; intro ρ _
        apply Finset.sum_congr rfl; intro ρ' hρ'
        rw [(Finset.mem_filter.1 hρ').2]
    _ = ∑ ρ' : SD Xt, Acoef At ρ' σ₀ * w (sdMap P hP.mono ρ') :=
        Finset.sum_fiberwise Finset.univ (sdMap P hP.mono) _
    _ = _ := by
        apply Finset.sum_congr rfl; intro ρ' _
        by_cases h : σ₀ ≤ carrier ρ'
        · have h' : P σ₀ ≤ carrier (sdMap P hP.mono ρ') := (carrier_sdMap hP ρ').symm ▸ hP.mono h
          rw [hw]
          simp only [h, h', ↓reduceDIte]
          rw [star hP hA hAt hcomp F G p q α x ρ' σ₀ h g h']
        · rw [acoef_zero hAt h, zero_mul]
          simp only [h, ↓reduceDIte]

end Main

end P2M_5edad6aa

open P2M_5edad6aa in
theorem solution {Xt X : Type} [PartialOrder Xt] [Fintype Xt] [CellPoset Xt] [PartialOrder X]
    [Fintype X] [CellPoset X] (hX : IsRegularCellPoset X) {K : Type} [Field K] [Fintype K]
    [CharP K 2] (P : Xt → X) (hP : IsCovering P) (A : (SD X → K) →ₗ[K] (X → K))
    (hA : IsApproxInverse A) (At : (SD Xt → K) →ₗ[K] (Xt → K)) (hAt : IsApproxInverse At)
    (hcomp : CompatibleApprox P hP.mono A At) (F G : PSheaf K X) (p q : ℕ) (α : Cochain F)
    (x : Chain (F.tensor G)) (hα : IsDeg p α) (hx : IsChainDeg (p + q) x) :
    transferSheafChain P hP.mono G (cellCap A p q F G α x) =
      cellCap At p q (F.pullback P hP.mono) (G.pullback P hP.mono) (pullCochain P hP.mono F α)
        (transferSheafChain P hP.mono (F.tensor G) x) :=
  mainLemma hP hA hAt hcomp F G p q α x
