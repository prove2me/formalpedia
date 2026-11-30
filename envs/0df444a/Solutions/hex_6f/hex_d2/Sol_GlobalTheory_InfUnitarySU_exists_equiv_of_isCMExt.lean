-- Prove2me | solution 1 for GlobalTheory.InfUnitarySU.exists_equiv_of_isCMExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:14:18.29079+00:00
-- url     : https://prove2.me/submissions/3b2d3a1a-c71a-47fa-9e5a-7e5fa7013c81

import Mathlib
import Definitions.hex_e8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd
import Definitions.hex_dc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicSplit
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_6d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSpecialUnitaryIso
import Theorems.hex_73.hex_95.Thm_GlobalTheory_InfUnitarySU_hermC_invariant_iff
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_96.hex_fc.Thm_GlobalTheory_Mem_VolExists_JR_map
import Theorems.hex_73.hex_71.Thm_GlobalTheory_Mem_VolExists_infEmb_sigR
import Theorems.hex_c4.hex_5d.Thm_GlobalTheory_Member_Arch_JR_map
import Theorems.hex_04.hex_1d.Thm_GlobalTheory_Member_Arch_form_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.TamUnf
noncomputable section
open ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory GlobalTheory.InfUnitarySU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [IsCMField E] [Algebra F E]
namespace GlobalTheory.InfUnitarySU
theorem _root_.solution {σ : E →ₐ[F] E} (hσ : IsCMExt F E σ) (r : ℕ) (G : Matrix (Fin r) (Fin r) E)
    (Ψ : Finset (E →+* ℂ)) (θ : Ψ → (Ainf F ⊗[F] E →+* ℂ)) (hθ : ∀ ρ : Ψ, IsInfEmb ρ.1 (θ ρ))
    (Φ : (Ainf F ⊗[F] E) ≃ₜ (Ψ → ℂ)) (hΦ : ∀ z ρ, Φ z ρ = θ ρ z) :
    ∃ f : ((Matrix.GeneralLinearGroup.det.comp (HR (Ainf F) σ Gᵀ).subtype).ker : Subgroup (HA (Ainf F) σ Gᵀ))
        ≃ₜ* realSU Ψ G,
      ∀ g ρ, ((f g : Ψ → GL (Fin r) ℂ) ρ : Matrix (Fin r) (Fin r) ℂ) =
        ((HA.mat (Ainf F) σ Gᵀ g.1 : GL (Fin r) (Ainf F ⊗[F] E)) : Matrix (Fin r) (Fin r) (Ainf F ⊗[F] E)).map
          (θ ρ) := by
  classical
  have hinj : ∀ x y : Ainf F ⊗[F] E, (∀ ρ, θ ρ x = θ ρ y) → x = y := fun x y h =>
    Φ.injective (funext fun ρ => by rw [hΦ, hΦ, h])
  have hminj : ∀ X Y : Matrix (Fin r) (Fin r) (Ainf F ⊗[F] E), (∀ ρ, X.map (θ ρ) = Y.map (θ ρ)) → X = Y :=
    fun X Y h => Matrix.ext fun i j => hinj _ _ fun ρ => congrFun (congrFun (h ρ) i) j
  have hlift : ∀ (x : Ψ → ℂ) ρ, θ ρ (Φ.symm x) = x ρ := fun x ρ => by rw [← hΦ, Φ.apply_symm_apply]
  have hcont : ∀ ρ, Continuous (θ ρ) := fun ρ => by
    have e : (θ ρ : Ainf F ⊗[F] E → ℂ) = fun z => Φ z ρ := funext fun z => (hΦ z ρ).symm
    rw [e]
    exact (continuous_apply ρ).comp Φ.continuous
  have hform : ∀ ρ (X : Matrix (Fin r) (Fin r) (Ainf F ⊗[F] E)),
      (Formalism.UG.cT (sigR (Ainf F) σ) X * JR (Ainf F) Gᵀ * X).map (θ ρ) =
        (X.map (θ ρ))ᴴ * Gᵀ.map ρ.1 * X.map (θ ρ) := fun ρ X => by
    rw [GlobalTheory.Member.Arch.form_map _ (θ ρ) (GlobalTheory.Mem.VolExists.infEmb_sigR hσ (hθ ρ)),
      GlobalTheory.Mem.VolExists.JR_map Gᵀ (hθ ρ)]
  have hJ : ∀ ρ, (JR (Ainf F) Gᵀ).map (θ ρ) = Gᵀ.map ρ.1 := fun ρ => GlobalTheory.Mem.VolExists.JR_map Gᵀ (hθ ρ)

  let K := ((Matrix.GeneralLinearGroup.det.comp (HR (Ainf F) σ Gᵀ).subtype).ker : Subgroup (HA (Ainf F) σ Gᵀ))
  let mat : K → GL (Fin r) (Ainf F ⊗[F] E) := fun g => HA.mat (Ainf F) σ Gᵀ g.1
  have hmatU : ∀ g : K, Formalism.UG.cT (sigR (Ainf F) σ) (mat g : Matrix (Fin r) (Fin r) (Ainf F ⊗[F] E)) * JR (Ainf F) Gᵀ *
      (mat g : Matrix (Fin r) (Fin r) (Ainf F ⊗[F] E)) = JR (Ainf F) Gᵀ := fun g => (g.1 : HR (Ainf F) σ Gᵀ).2
  have hmatD : ∀ g : K, (mat g : Matrix (Fin r) (Fin r) (Ainf F ⊗[F] E)).det = 1 := fun g => by
    have h := g.2
    rw [MonoidHom.mem_ker, Units.ext_iff] at h
    exact h.trans Units.val_one

  let fw : K → Ψ → GL (Fin r) ℂ := fun g ρ => Units.map ((θ ρ).mapMatrix (m := Fin r)).toMonoidHom (mat g)
  have hfw : ∀ g ρ, ((fw g ρ : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) = (mat g : Matrix (Fin r) (Fin r) (Ainf F ⊗[F] E)).map (θ ρ) :=
    fun g ρ => rfl
  have hfwm : ∀ g, fw g ∈ realSU Ψ G := fun g ρ => by
    refine ⟨?_, (hermC_invariant_iff ρ.1 G _).2 ?_⟩
    · rw [hfw, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hmatD, map_one]
    · rw [hfw, ← hform, hmatU, hJ]

  let lm : (Ψ → Matrix (Fin r) (Fin r) ℂ) → Matrix (Fin r) (Fin r) (Ainf F ⊗[F] E) :=
    fun t i j => Φ.symm fun ρ => t ρ i j
  have hlm : ∀ t ρ, (lm t).map (θ ρ) = t ρ := fun t ρ => Matrix.ext fun i j => hlift _ ρ
  let ts : realSU Ψ G → Ψ → Matrix (Fin r) (Fin r) ℂ := fun t ρ => ((t.1 ρ : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)
  let tsi : realSU Ψ G → Ψ → Matrix (Fin r) (Fin r) ℂ :=
    fun t ρ => (((t.1 ρ)⁻¹ : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)
  have hmap1 : ∀ ρ, (1 : Matrix (Fin r) (Fin r) (Ainf F ⊗[F] E)).map (θ ρ) = 1 := fun ρ =>
    Matrix.map_one _ (map_zero _) (map_one _)
  have h1 : ∀ t, lm (ts t) * lm (tsi t) = 1 := fun t => hminj _ _ fun ρ => by
    rw [Matrix.map_mul, hlm, hlm, hmap1]
    exact (t.1 ρ).mul_inv
  have h2 : ∀ t, lm (tsi t) * lm (ts t) = 1 := fun t => hminj _ _ fun ρ => by
    rw [Matrix.map_mul, hlm, hlm, hmap1]
    exact (t.1 ρ).inv_mul
  let U : realSU Ψ G → GL (Fin r) (Ainf F ⊗[F] E) := fun t => ⟨lm (ts t), lm (tsi t), h1 t, h2 t⟩
  have hUm : ∀ t, U t ∈ HR (Ainf F) σ Gᵀ := fun t => hminj _ _ fun ρ => by
    show (Formalism.UG.cT (sigR (Ainf F) σ) (lm (ts t)) * JR (Ainf F) Gᵀ * lm (ts t)).map (θ ρ) = _
    rw [hform, hJ, hlm]
    exact (hermC_invariant_iff ρ.1 G _).1 (t.2 ρ).2
  have hUd : ∀ t, (lm (ts t)).det = 1 := fun t => hinj _ _ fun ρ => by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hlm, map_one]
    exact (t.2 ρ).1
  let bw : realSU Ψ G → K := fun t => ⟨(⟨U t, hUm t⟩ : HR (Ainf F) σ Gᵀ), by
    rw [MonoidHom.mem_ker, Units.ext_iff]
    exact hUd t⟩
  have hbw : ∀ t, mat (bw t) = U t := fun t => rfl
  have hm : Continuous fun g : K => (mat g : Matrix (Fin r) (Fin r) (Ainf F ⊗[F] E)) :=
    Units.continuous_val.comp ((continuous_subtype_val (p := (· ∈ HR (Ainf F) σ Gᵀ))).comp continuous_subtype_val)
  have hmi : Continuous fun g : K => (((mat g)⁻¹ : GL (Fin r) (Ainf F ⊗[F] E)) : Matrix (Fin r) (Fin r) (Ainf F ⊗[F] E)) :=
    Units.continuous_coe_inv.comp ((continuous_subtype_val (p := (· ∈ HR (Ainf F) σ Gᵀ))).comp continuous_subtype_val)
  have hts : ∀ ρ, Continuous fun t : realSU Ψ G => ts t ρ := fun ρ =>
    Units.continuous_val.comp ((continuous_apply ρ).comp continuous_subtype_val)
  have htsi : ∀ ρ, Continuous fun t : realSU Ψ G => tsi t ρ := fun ρ =>
    Units.continuous_coe_inv.comp ((continuous_apply ρ).comp continuous_subtype_val)
  have hlmc : ∀ s : realSU Ψ G → Ψ → Matrix (Fin r) (Fin r) ℂ, (∀ ρ, Continuous fun t => s t ρ) →
      Continuous fun t => lm (s t) := fun s hs =>
    continuous_pi fun i => continuous_pi fun j => Φ.continuous_symm.comp
      (continuous_pi fun ρ => (hs ρ).matrix_elem i j)
  have hU : Continuous U := Units.continuous_iff.2 ⟨hlmc ts hts, hlmc tsi htsi⟩
  refine ⟨{ toFun := fun g => ⟨fw g, hfwm g⟩
            invFun := bw
            left_inv := fun g => ?_
            right_inv := fun t => ?_
            map_mul' := fun g h => ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun g ρ => rfl⟩
  · apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    exact hminj _ _ fun ρ => (hlm _ ρ).trans (hfw g ρ)
  · apply Subtype.ext
    funext ρ
    apply Units.ext
    exact hlm (ts t) ρ
  · apply Subtype.ext
    funext ρ
    apply Units.ext
    show (((mat g * mat h : GL (Fin r) (Ainf F ⊗[F] E)) : Matrix (Fin r) (Fin r) (Ainf F ⊗[F] E))).map (θ ρ) =
      (mat g : Matrix (Fin r) (Fin r) (Ainf F ⊗[F] E)).map (θ ρ) * (mat h : Matrix (Fin r) (Fin r) (Ainf F ⊗[F] E)).map (θ ρ)
    rw [Units.val_mul, Matrix.map_mul]
  · refine Continuous.subtype_mk (continuous_pi fun ρ => Units.continuous_iff.2 ⟨?_, ?_⟩) _
    · exact hm.matrix_map (hcont ρ)
    · exact hmi.matrix_map (hcont ρ)
  · exact Continuous.subtype_mk (Continuous.subtype_mk hU hUm) _
end GlobalTheory.InfUnitarySU
