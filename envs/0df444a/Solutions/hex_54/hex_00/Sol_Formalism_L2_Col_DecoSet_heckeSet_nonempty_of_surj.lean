-- Prove2me | solution 1 for Formalism.L2.Col.DecoSet.heckeSet_nonempty_of_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:05:14.926167+00:00
-- url     : https://prove2.me/submissions/6610d0d8-4e3f-4640-b929-609b883cd9a4

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_67.hex_e5.Thm_Formalism_L2_Col_exists_heckeNbr
import Theorems.hex_74.hex_63.Thm_Formalism_L2_Col_Deco_Ok_replN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace DecoSet
theorem _root_.solution (d : DecoSet E n ST SG) (P : HeightOneSpectrum (𝓞 E))
    (hne : conjPrime₂ P ≠ P) (hST : ∀ Q : ST, Q.1 ≠ P ∧ Q.1 ≠ conjPrime₂ P) (hSG : ∀ w : SG, w.1 ≠ P ∧ w.1 ≠ conjPrime₂ P)
    {i : ℕ} (φ : d.1.N →ₗ[𝓞 E] (Fin i → 𝓞 E ⧸ (conjPrime₂ P).asIdeal)) (hφ : Function.Surjective φ) :
    (d.heckeSet P.asIdeal i).Nonempty := by
  obtain ⟨N', hl, hu, hnb, hsame⟩ := exists_heckeNbr d.2.lat d.2.uni P hne φ hφ
  exact ⟨⟨{ N := N', f := d.1.f, be := d.1.be },
    d.2.replN hl hu (fun Q => hsame Q.1 (hST Q).1 (hST Q).2) (fun w => hsame w.1 (hSG w).1 (hSG w).2)⟩,
    hnb, rfl, rfl⟩
end DecoSet
end Formalism.L2.Col
