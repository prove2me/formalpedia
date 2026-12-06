-- Prove2me | solution 1 for UpperTheory.Gal.CertificateRingHomMap.seedGU_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:55:47.218244+00:00
-- url     : https://prove2.me/submissions/cbb73555-6206-4a49-bcdc-a51aa393175d

import Mathlib
import Definitions.hex_9f.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CompLocOfApart
import Definitions.hex_8a.hex_f0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_GenericMulOfProd
import Definitions.hex_28.hex_a4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CentralEig2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefU GlobalTheory.PRep Formalism.L2.Host GlobalTheory.HeckeGal
open GlobalTheory.LFun (KGL IsSatVecGL heckeVec satEig)
open GlobalTheory.CongL (SatU)
open GlobalTheory.Cong (Apart)
open GlobalTheory.LKDef.HeckeTraceForms (forms)
open scoped Classical
open UpperTheory UpperTheory.Gal UpperTheory.Gal.CertificateRingHomMap
namespace UpperTheory.Gal.CertificateRingHomMap
theorem _root_.solution (h1 : ZetaEx) (h2 : VecU) (h3 : SphType) (h4 : FormGU) (h5 : KapOf) (h6 : LevOpen) (h7 : LevCompact) : SeedGU := by
  intro E _ _ _ n hn d x hd hx π W hW j Up hUp w₀ hw₀ hu J χ hJo hJc hT
  obtain ⟨ζ, hζ⟩ := h1 E n d x hd hx
  obtain ⟨S, Kw, hS, rfl, hsph, f, hf, hf0, hfix⟩ := h2 E n π W hW Up hUp w₀ hw₀ hu J χ hJo hJc hT
  have hχ := (h3 E n π w₀ hw₀).2 _ χ hT
  obtain ⟨Φ, ψ, hΦ, hψ⟩ := h4 E n x ζ hζ π W j Up w₀ hw₀ S Kw hS χ hχ f hf hf0 hfix
  obtain ⟨κ, hκ⟩ := h5 E n hn x ζ hζ π.V W j Up w₀ S Kw hS χ hχ Φ ψ hΦ hψ
  exact ⟨S, Kw, Φ, κ, hS, rfl, hχ, h6 E n S Kw hS.opn, h7 E n Up w₀ hw₀ S Kw hS, hsph, hΦ, hκ⟩
end UpperTheory.Gal.CertificateRingHomMap
