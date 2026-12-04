-- Prove2me | solution 1 for GlobalTheory.GeomConn.ReadOn.eq_of_isPreconnected
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:04:28.611697+00:00
-- url     : https://prove2.me/submissions/ad4eee06-6097-4ba5-b6f2-e6f2f52fa72e

import Mathlib
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_ad.hex_7e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompOrd
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_33.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsOpenSameModel
import Definitions.hex_8a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteImageOfLocallyConstantOnHolomorphicFamilie
import Definitions.hex_9a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsFiniteExtGeomIntegralLocalization
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MemRangeOfIsAlgebraicRatFun
import Definitions.hex_06.hex_28.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LinearDisjointAlgebraicClosure
import Theorems.hex_72.hex_bf.Thm_GlobalTheory_GeomConn_ReadOn_eventually
import Theorems.hex_06.hex_8e.Thm_GlobalTheory_GeomConn_ReadOn_unique
import Theorems.hex_37.hex_7a.Thm_GlobalTheory_Reg_evLaws_genFr_atlas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeomConn
open NumberField Topology Filter ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.Reg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}

theorem solution {U : Formalism.L2.PjFree.Unf Xo c σ r} (hσ : Formalism.L2.PjFree.GoodEmb c σ)
    (hU : Formalism.L2.PjFree.IsUnf U) {A : Type} [CommRing A] [Algebra c.F A] [Algebra.Smooth c.F A] {yA : FrPt Xo c A}
    (hc : IsPreconnected {g : A → ℂ | ∃ ρ : A →+* ℂ, ρ.comp (algebraMap c.F A) = σ ∧ ⇑ρ = g})
    {f f' : A → ℂ} {k k' : U.Comp} (h : ReadOn U yA f k) (h' : ReadOn U yA f' k') : k = k' := by
  obtain ⟨hL, -, -, -⟩ := evLaws_genFr_atlas E H Dw l Xo c
  have hmem : ∀ {f k}, ReadOn U yA f k → ∃ ρ : A →+* ℂ, ρ.comp (algebraMap c.F A) = σ ∧ ⇑ρ = f := by
    rintro f k ⟨ψ, -, -, -, hψ, -⟩
    exact ⟨ψ.toRingHom, RingHom.ext fun a => ψ.commutes a, funext hψ⟩
  have key := hc.induction₂' (fun f g => ∀ k, ReadOn U yA f k → ReadOn U yA g k) (by
    rintro _ ⟨ρ, hρ, rfl⟩
    let ψ : A →ₐ[c.F] CAt σ := { (show A →+* CAt σ from ρ) with commutes' := fun a => RingHom.congr_fun hρ a }
    obtain ⟨z, hz⟩ := hL.bc _ _ ψ yA
    obtain ⟨k₀, x, t, ht⟩ := hU.2.2.1 z
    have h₀ : ReadOn U yA ρ k₀ := ⟨ψ, z, x, t, fun _ => rfl, hz, ht⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (h₀.eventually hσ hU), self_mem_nhdsWithin] with g hg hgs
    exact ⟨fun k hk => h₀.unique hU hk ▸ hg hgs, fun k hk => (hg hgs).unique hU hk ▸ h₀⟩)
    (fun _ _ _ _ _ _ h₁ h₂ k hk => h₂ k (h₁ k hk)) (hmem h) (hmem h')
  exact (key k h).unique hU h'
