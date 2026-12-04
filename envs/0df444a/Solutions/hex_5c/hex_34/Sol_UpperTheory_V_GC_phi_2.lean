-- Prove2me | solution 2 for UpperTheory.V.GC.phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:00:57.618841+00:00
-- url     : https://prove2.me/submissions/397f58f2-f7e0-47be-81c6-64df44357b0a

import Definitions.hex_ee.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_GLinkQuot
import Definitions.hex_72.hex_2d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_PhiGam
import Definitions.hex_8e.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_Imports
import Theorems.hex_24.hex_52.Thm_UpperTheory_V_GC_phiGam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.Fr UpperTheory.V.GC
namespace UpperTheory.V.GC
theorem _root_.solution :
    ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [CharP k l] (Φ : Fr.Frame l k) (S : Finset (HeightOneSpectrum (𝓞 F))) (K : Subgroup (G F Ω)) (π : G F Ω →* Φ.Γ) (ι : ∀ v, Φ.Gv v →* G F Ω) (A : Φ.V → ValuationSubring Ω) (pl : Φ.V → HeightOneSpectrum (𝓞 F)) (e : Φ.Inf ≃ InfinitePlace F) (c : Φ.Inf → G F Ω), FLink l Φ S K π ι A pl e c → Alg.PhiCond Φ.Γ l := by
  intro F Ω _ _ _ _ _ l _ k _ _ Φ S K π ι A pl e c h
  exact UpperTheory.V.GC.phiGam F Ω l S K Φ.Γ π h.g
end UpperTheory.V.GC
