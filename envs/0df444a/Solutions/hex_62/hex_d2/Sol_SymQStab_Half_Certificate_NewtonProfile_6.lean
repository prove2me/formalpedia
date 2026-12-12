-- Prove2me | solution 1 for SymQStab.Half.Certificate.NewtonProfile_6
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:35:54.416905+00:00
-- url     : https://prove2.me/submissions/81477c60-bde9-4e50-aeba-db4d30ab761d


/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Adapted the released assembly to use the registered certificate lemmas.

Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
import Theorems.hex_29.hex_cc.Thm_SymQStab_Half_Certificate_NewtonProfile_1
import Theorems.hex_be.hex_ea.Thm_SymQStab_Half_Certificate_NewtonProfile_2
import Theorems.hex_30.hex_50.Thm_SymQStab_Half_Certificate_NewtonProfile_5
import Definitions.hex_c5.hex_ab.Def_YuHalf_Profile_IsoHelpers
import Mathlib.Tactic.IntervalCases
import Definitions.hex_69.hex_8a.Def_YuHalf_Profile_NewtonFormulas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
open Classical
open YuHalf.Cert
open YuHalf.Cert.ProfileEval
open YuHalf.Profile.IsoHelpers
open YuHalf.Profile.NewtonOk

namespace YuHalf.Profile.NewtonOk

open Classical
open YuHalf.Cert
open YuHalf.Cert.ProfileEval
open YuHalf.Profile.IsoHelpers

noncomputable section

private theorem B_hull_rad_zero_ok_rad : ∀ {a b : B}
    (haR : a.R = 0) (hbR : b.R = 0) (hle : a.M ≤ b.M), (B.hull a b).ok = band a.ok b.ok ∧
    (B.hull a b).rad ≤ (b.mid - a.mid) / 2 + 3 / 2 ^ 96 ∧
    a.mid - 3 / 2 ^ 96 ≤ (B.hull a b).lbOf ∧
    (B.hull a b).ubOf ≤ b.mid + 3 / 2 ^ 96 := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem B_mul_ok_rad : ∀ {a b : B} {A K : ℝ}
    (hA : |a.mid| + a.rad ≤ A) (hK : |b.mid| + b.rad ≤ K)
    (hA8 : A ≤ 8) (hK512 : K ≤ 512), (B.mul a b).ok = band a.ok b.ok ∧
    (B.mul a b).rad ≤ A * b.rad + K * a.rad + 4 / 2 ^ 96 := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem B_sq_ok_rad : ∀ {a : B} {K : ℝ} (hK : |a.mid| + a.rad ≤ K), (B.sq a).ok = a.ok ∧ (B.sq a).rad ≤ 2 * K * a.rad + 2 / 2 ^ 96 := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem B_sub_ok_rad : ∀ {a b : B}
    (hb : |b.mid| ≤ 1024) (hab : |a.mid - b.mid| ≤ 1024), (B.sub a b).ok = band a.ok b.ok ∧ (B.sub a b).rad = a.rad + b.rad := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem e_ext_collar_bounds : ∀ {c : ℝ}
    (hc0 : 1 / 256 - 2 / 2 ^ 96 ≤ c) (hc1 : c ≤ 1 / 4 + 2 / 2 ^ 96), 47 / 100 ≤ e_ext c ∧ e_ext c ≤ 191 / 100 ∧
    442 / 1000 ≤ (Real.sqrt Real.pi / 2) * (1 - 2 * c) ∧
    (Real.sqrt Real.pi / 2) * (1 - 2 * c) ≤ 8794 / 10000 := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.2.2.2.1

private theorem erfInt32_ok_rad : ∀ {eB : B}
    (hok : eB.ok = true) (hR : eB.R = 0)
    (he_lo : 1 / 4 ≤ eB.mid) (he_hi : eB.mid ≤ 195 / 100), (erfInt32 eB).ok = true ∧ (erfInt32 eB).rad ≤ 3 / 2 ^ 51 := SymQStab.Half.Certificate.NewtonProfile_2.2.2

private theorem erfInt_191_100_gt : (8794 / 10000 : ℝ) < erfInt_real_aux (191 / 100) := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.2.2.1

private theorem erfInt_47_100_bounds : 43 / 100 < erfInt_real_aux (47 / 100) ∧ erfInt_real_aux (47 / 100) < 442 / 1000 := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.1

private theorem erfInt_89_100_gt : (69 / 100 : ℝ) < erfInt_real_aux (89 / 100) := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.2.1

private theorem expNeg32_ok_rad : ∀ {uB : B} {u : ℝ}
    (hok : uB.ok = true) (hu : Bmem uB u)
    (hlb : 0 ≤ uB.lbOf) (hub : uB.ubOf ≤ 4) (hrad : uB.rad ≤ 1 / 2 ^ 30), (expNeg32 uB).ok = true ∧
    (expNeg32 uB).rad ≤ 2 ^ 46 / 2 ^ 96 + 2 ^ 24 * uB.rad + 2 ^ 30 / 2 ^ 96 := SymQStab.Half.Certificate.NewtonProfile_2.2.1

private theorem exp_neg_ge_of_le_37_10 : ∀ {u : ℝ} (hu : u ≤ 37 / 10), (1 / 64 : ℝ) ≤ Real.exp (-u) := SymQStab.Half.Certificate.NewtonProfile_1.1

private theorem sub_erfInt_mono : ∀ {a b : ℝ} (hab : a ≤ b), a - erfInt_real_aux a ≤ b - erfInt_real_aux b := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.2.2.2.2.1

private theorem B_rad_nonneg : ∀ (a : B), 0 ≤ a.rad := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem abs_le_abs_sub_add : ∀ (m x : ℝ), |m| ≤ |x - m| + |x| := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.2.2.2.2.2.2.2.2.1

private theorem abs_one_sub_le : ∀ (x : ℝ), |1 - x| ≤ 1 + |x| := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem am_eq_abs_mid : ∀ (a : B), (B.am a : ℝ) / 2 ^ 96 = |a.mid| := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem cO_eq : (B.cO : ℝ) = 2 ^ 192 := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem cS_eq : (B.cS : ℝ) = 2 ^ 96 := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem nat_shl_eq : ∀ (x n : ℕ), Nat.shiftLeft x n = x * 2 ^ n := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.2.2.2.2.2.1

private theorem nat_shr_eq : ∀ (x n : ℕ), Nat.shiftRight x n = x / 2 ^ n := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.2.2.2.2.2.2.1

private theorem newtonStep60_contract_quad : ∀ {t60 x60 n : ℕ} {eStar Wx D U P D' : ℝ}
    (he_lo : 47 / 100 ≤ eStar) (he_hi : eStar ≤ 191 / 100)
    (ht_err : |(t60 : ℝ) / 2 ^ 60 - erfInt_real_aux eStar| ≤ 2 / 2 ^ 60)
    (hn : 12 ≤ n)
    (hx_lo : 2 / 5 ≤ (x60 : ℝ) / 2 ^ 60) (hx_hi : (x60 : ℝ) / 2 ^ 60 ≤ Wx)
    (hWx : Wx ≤ 192 / 100)
    (hD_bound : eStar - D ≤ (x60 : ℝ) / 2 ^ 60)
    (hU_bound : (x60 : ℝ) / 2 ^ 60 ≤ eStar + U)
    (hD0 : 0 ≤ D) (hD_hi : D ≤ 104 / 100) (hU0 : 0 ≤ U) (hU_hi : U ≤ 1 / 10)
    (hP : 64 * (2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 180 / 2 ^ 60 +
            (D + 2 * U) * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60)) +
            2 / 2 ^ 60 ≤ P)
    (hP_small : P ≤ 1 / 50)
    (hD'_left : 2 * D ^ 2 + P ≤ D') (hD'_quad : 4 * U ^ 2 + P ≤ D'), 2 / 5 ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    eStar - D' ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ≤ eStar + P ∧
    |(newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 - exactNewton eStar ((x60 : ℝ) / 2 ^ 60)| ≤ P := SymQStab.Half.Certificate.NewtonProfile_5.2

private theorem newtonStep60_contract_split : ∀ {t60 x60 n : ℕ} {eStar Wx D U P D_split D' : ℝ}
    (he_lo : 47 / 100 ≤ eStar) (he_hi : eStar ≤ 191 / 100)
    (ht_err : |(t60 : ℝ) / 2 ^ 60 - erfInt_real_aux eStar| ≤ 2 / 2 ^ 60)
    (hn : 12 ≤ n)
    (hx_lo : 2 / 5 ≤ (x60 : ℝ) / 2 ^ 60) (hx_hi : (x60 : ℝ) / 2 ^ 60 ≤ Wx)
    (hWx : Wx ≤ 192 / 100)
    (hD_bound : eStar - D ≤ (x60 : ℝ) / 2 ^ 60)
    (hU_bound : (x60 : ℝ) / 2 ^ 60 ≤ eStar + U)
    (hD0 : 0 ≤ D) (hD_hi : D ≤ 104 / 100) (hU0 : 0 ≤ U) (hU_hi : U ≤ 1 / 10)
    (hP : 64 * (2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 180 / 2 ^ 60 +
            (D + 2 * U) * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60)) +
            2 / 2 ^ 60 ≤ P)
    (hP_small : P ≤ 1 / 50)
    (_hDs_lo : 0 ≤ D_split) (_hDs_hi : D_split ≤ D) (_hDs_191 : D_split ≤ 191 / 100)
    (hWD1 : (Wx / 2) * D_split + D_split ^ 2 / 4 ≤ 1)
    (hWD2 : ((191 / 100 - D_split) / 2) * D + D ^ 2 / 4 ≤ 1)
    (hD'_poly1 : polyQPrim (Wx / 2) D_split + P ≤ D')
    (hD'_poly2 : polyQPrim ((191 / 100 - D_split) / 2) D + P ≤ D')
    (hD'_quad : 4 * U ^ 2 + P ≤ D'), 2 / 5 ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    eStar - D' ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ≤ eStar + P ∧
    |(newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 - exactNewton eStar ((x60 : ℝ) / 2 ^ 60)| ≤ P := SymQStab.Half.Certificate.NewtonProfile_5.1

private theorem nonneg_of_zero_le : ∀ {x : B} (hok : x.ok = true) (hlb : 0 ≤ x.lbOf), B.nonneg x = true := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem shr_bounds_nat : ∀ (x n : ℕ), ((Nat.shiftRight x n : ℕ) : ℝ) * 2 ^ n ≤ x ∧
    (x : ℝ) ≤ ((Nat.shiftRight x n : ℕ) + 1) * 2 ^ n := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem newtonErfGuess96_acc {tB : B} {eStar : ℝ}
    (htB_R : tB.R = 0)
    (he_lo : 47 / 100 ≤ eStar) (he_hi : eStar ≤ 191 / 100)
    (htStar_lo : 442 / 1000 ≤ erfInt_real_aux eStar)
    (htStar_hi : erfInt_real_aux eStar ≤ 8794 / 10000)
    (htB_err : |tB.mid - erfInt_real_aux eStar| ≤ 1 / 2 ^ 64) :
    |(newtonErfGuess96 tB : ℝ) / 2 ^ 96 - eStar| ≤ 3 / 2 ^ 45 := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hS60 : (0 : ℝ) < 2 ^ 60 := by positivity
  have htB_mid_lo : 441 / 1000 ≤ tB.mid := by
    have h1 := (abs_le.mp htB_err).1
    have hc : (1 : ℝ) / 2 ^ 64 ≤ 1 / 1000 := by norm_num
    linarith
  have htB_mid_hi : tB.mid ≤ 881 / 1000 := by
    have h1 := (abs_le.mp htB_err).2
    have hc : (1 : ℝ) / 2 ^ 64 ≤ 1 / 1000 := by norm_num
    linarith
  have hcO_le : B.cO ≤ tB.M := by
    have h1 : 0 ≤ ((tB.M : ℝ) - 2 ^ 192) / 2 ^ 96 := by unfold B.mid at htB_mid_lo; linarith
    have h2 : (B.cO : ℝ) ≤ tB.M := by
      rw [cO_eq]; linarith [(le_div_iff₀ hS).mp h1]
    exact (Nat.cast_le (α := ℝ)).mp h2
  have hloNat_mid : (B.loNat tB : ℝ) / 2 ^ 96 = tB.mid := by
    unfold B.loNat B.mid
    rw [htB_R, Nat.add_eq, Nat.add_zero, Nat.sub_eq, Nat.cast_sub hcO_le, cO_eq]
  unfold newtonErfGuess96
  dsimp only []
  generalize hq60_def : Nat.shiftRight (B.loNat tB) 36 = q60
  have hq60_approx : 0 ≤ tB.mid - (q60 : ℝ) / 2 ^ 60 ∧ tB.mid - (q60 : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 60 := by
    obtain ⟨h1R, h2R⟩ := shr_bounds_nat (B.loNat tB) 36
    rw [hq60_def] at h1R h2R
    rw [← hloNat_mid, show (2 : ℝ) ^ 96 = 2 ^ 36 * 2 ^ 60 by norm_num]
    constructor
    · rw [sub_nonneg, div_le_div_iff₀ hS60 (by positivity)]; linarith
    · rw [show (B.loNat tB : ℝ) / (2 ^ 36 * 2 ^ 60) - (q60 : ℝ) / 2 ^ 60 =
        ((B.loNat tB : ℝ) - (q60 : ℝ) * 2 ^ 36) / (2 ^ 36 * 2 ^ 60) by ring,
        div_le_div_iff₀ (by positivity) hS60]
      linarith
  clear hq60_def
  have hq60_lt_two60 : q60 ≤ Nat.shiftLeft 2 60 := by
    have h1 : (q60 : ℝ) / 2 ^ 60 < 2 := by linarith [hq60_approx.1]
    have h2 : ((Nat.shiftLeft 2 60 : ℕ) : ℝ) = 2 * 2 ^ 60 := by
      rw [nat_shl_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h3 : (q60 : ℝ) < Nat.shiftLeft 2 60 := by rw [h2]; linarith [(div_lt_iff₀ hS60).mp h1]
    exact ((Nat.cast_lt (α := ℝ)).mp h3).le
  generalize ht60_def : B.natMin (Nat.shiftLeft 2 60) q60 = t60
  have ht60_eq : t60 = q60 := by
    rw [← ht60_def]
    unfold B.natMin
    cases hb : Nat.blt (Nat.shiftLeft 2 60) q60
    · rfl
    · have : Nat.shiftLeft 2 60 < q60 := Eq.mp Nat.blt_eq hb; omega
  clear ht60_def
  have ht_err : |(t60 : ℝ) / 2 ^ 60 - erfInt_real_aux eStar| ≤ 2 / 2 ^ 60 := by
    rw [ht60_eq]
    have h1 := abs_sub_le ((q60 : ℝ) / 2 ^ 60) tB.mid (erfInt_real_aux eStar)
    have h2 : |(q60 : ℝ) / 2 ^ 60 - tB.mid| ≤ 1 / 2 ^ 60 :=
      abs_le.mpr ⟨by linarith [hq60_approx.2], by linarith [hq60_approx.1]⟩
    have hc : (1 : ℝ) / 2 ^ 64 ≤ 1 / 2 ^ 60 := by norm_num
    linarith
  -- Initial iterate x0 = t60 / 2^60 bounds:
  have hx0_lo : 2 / 5 ≤ (t60 : ℝ) / 2 ^ 60 := by
    have h1 := (abs_le.mp ht_err).1
    have hc : (2 : ℝ) / 2 ^ 60 ≤ 1 / 1000 := by norm_num
    linarith
  have hx0_hi : (t60 : ℝ) / 2 ^ 60 ≤ 89 / 100 := by
    have h1 := (abs_le.mp ht_err).2
    have hc : (2 : ℝ) / 2 ^ 60 ≤ 1 / 1000 := by norm_num
    linarith
  have hx0_U : (t60 : ℝ) / 2 ^ 60 ≤ eStar + 0 := by
    have hsub := sub_erfInt_mono he_lo
    have h47 := erfInt_47_100_bounds.2
    have herr := (abs_le.mp ht_err).2
    have hc : (2 : ℝ) / 2 ^ 60 ≤ 1 / 1000 := by norm_num
    linarith
  have hx0_D : eStar - 104 / 100 ≤ (t60 : ℝ) / 2 ^ 60 := by
    have hsub := sub_erfInt_mono he_hi
    have h191 := erfInt_191_100_gt
    have herr := (abs_le.mp ht_err).1
    have hc : (2 : ℝ) / 2 ^ 60 ≤ 1 / 10000 := by norm_num
    linarith
  -- Step 1: n = 12, Wx = 89/100, D = 104/100, U = 0, Ds = 104/100 -> D1 = 70/100, U1 = 1/10^6
  have hstep1 := newtonStep60_contract_split
    (t60 := t60) (x60 := t60) (n := 12)
    (Wx := 89 / 100) (D := 104 / 100) (U := 0) (P := 1 / 10 ^ 6)
    (D_split := 104 / 100) (D' := 70 / 100)
    he_lo he_hi ht_err (by omega) hx0_lo hx0_hi (by norm_num) hx0_D hx0_U
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [polyQPrim]) (by norm_num [polyQPrim]) (by norm_num)
  generalize hx1_def : newtonStep60 t60 t60 12 = x1 at hstep1 ⊢
  clear hx1_def
  obtain ⟨hx1_lo, hx1_D, hx1_U, hx1_err⟩ := hstep1
  have hx1_Wx : (x1 : ℝ) / 2 ^ 60 ≤ 29 / 20 := by
    let x0 := (t60 : ℝ) / 2 ^ 60
    have hx0_le_e : x0 ≤ eStar := by dsimp only [x0]; linarith
    have hnum_ub : erfInt_real_aux eStar - erfInt_real_aux x0 ≤ 21 / 100 := by
      have hsub := sub_erfInt_mono hx0_hi
      have h89 := erfInt_89_100_gt
      have herr := (abs_le.mp ht_err).1
      have hc : (2 : ℝ) / 2 ^ 60 ≤ 1 / 100 := by norm_num
      dsimp only [x0]; linarith
    have hden_lb : (2 / 5 : ℝ) ≤ Real.exp (-(x0 ^ 2)) := by
      have hx0_sq : x0 ^ 2 ≤ 4 / 5 := by dsimp only [x0]; nlinarith [hx0_lo, hx0_hi]
      have h1 : 1 - x0 ^ 2 / 4 ≤ Real.exp (-(x0 ^ 2) / 4) := by
        linarith [Real.add_one_le_exp (-(x0 ^ 2) / 4)]
      have hpow := pow_le_pow_left₀ (by norm_num) ((by linarith : (4 / 5 : ℝ) ≤ 1 - x0 ^ 2 / 4).trans h1) 4
      have hexp : (Real.exp (-(x0 ^ 2) / 4)) ^ 4 = Real.exp (-(x0 ^ 2)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      exact (by norm_num : (2 / 5 : ℝ) ≤ (4 / 5 : ℝ) ^ 4).trans (hpow.trans_eq hexp)
    have hex_ub : exactNewton eStar x0 ≤ 283 / 200 := by
      unfold exactNewton
      have hdiv : (erfInt_real_aux eStar - erfInt_real_aux x0) / Real.exp (-(x0 ^ 2)) ≤
          (21 / 100) / (2 / 5) := by
        rw [div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
        nlinarith [Real.exp_pos (-(x0 ^ 2))]
      dsimp only [x0] at hdiv ⊢; linarith [hx0_hi]
    have herr1 := (abs_le.mp hx1_err).2
    have hc : (1 : ℝ) / 10 ^ 6 ≤ 1 / 100 := by norm_num
    dsimp only [x0] at hex_ub
    linarith
  -- Step 2: n = 12, Wx = 29/20, D = 70/100, U = 1/10^6, Ds = 55/100 -> D2 = 45/100, U2 = 1/1000
  have hstep2 := newtonStep60_contract_split
    (t60 := t60) (x60 := x1) (n := 12)
    (Wx := 29 / 20) (D := 70 / 100) (U := 1 / 10 ^ 6) (P := 1 / 1000)
    (D_split := 55 / 100) (D' := 45 / 100)
    he_lo he_hi ht_err (by omega) hx1_lo hx1_Wx (by norm_num) hx1_D hx1_U
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [polyQPrim]) (by norm_num [polyQPrim]) (by norm_num)
  generalize hx2_def : newtonStep60 t60 x1 12 = x2 at hstep2 ⊢
  clear hx2_def
  obtain ⟨hx2_lo, hx2_D, hx2_U, _⟩ := hstep2
  -- Step 3: n = 16, Wx = 192/100, D = 45/100, U = 1/1000, Ds = 35/100 -> D3 = 24/100, U3 = 21/10000
  have hstep3 := newtonStep60_contract_split
    (t60 := t60) (x60 := x2) (n := 16)
    (Wx := 192 / 100) (D := 45 / 100) (U := 1 / 1000) (P := 21 / 10000)
    (D_split := 35 / 100) (D' := 24 / 100)
    he_lo he_hi ht_err (by omega) hx2_lo (by linarith) (le_rfl) hx2_D hx2_U
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [polyQPrim]) (by norm_num [polyQPrim]) (by norm_num)
  generalize hx3_def : newtonStep60 t60 x2 16 = x3 at hstep3 ⊢
  clear hx3_def
  obtain ⟨hx3_lo, hx3_D, hx3_U, _⟩ := hstep3
  -- Step 4: n = 20, Wx = 192/100, D = 24/100, U = 21/10000, Ds = 19/100 -> D4 = 84/1000, U4 = 3/10^6
  have hstep4 := newtonStep60_contract_split
    (t60 := t60) (x60 := x3) (n := 20)
    (Wx := 192 / 100) (D := 24 / 100) (U := 21 / 10000) (P := 3 / 10 ^ 6)
    (D_split := 19 / 100) (D' := 84 / 1000)
    he_lo he_hi ht_err (by omega) hx3_lo (by linarith) (le_rfl) hx3_D hx3_U
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [polyQPrim]) (by norm_num [polyQPrim]) (by norm_num)
  generalize hx4_def : newtonStep60 t60 x3 20 = x4 at hstep4 ⊢
  clear hx4_def
  obtain ⟨hx4_lo, hx4_D, hx4_U, _⟩ := hstep4
  have hx4_Wx : (x4 : ℝ) / 2 ^ 60 ≤ 192 / 100 := by
    have hc : (3 : ℝ) / 10 ^ 6 ≤ 1 / 100 := by norm_num
    linarith
  -- Step 5: n = 24, Wx = 192/100, D = 84/1000, U = 3/10^6, Ds = 70/1000 -> D5 = 122/10000, U5 = 2/10^9
  have hstep5 := newtonStep60_contract_split
    (t60 := t60) (x60 := x4) (n := 24)
    (Wx := 192 / 100) (D := 84 / 1000) (U := 3 / 10 ^ 6) (P := 2 / 10 ^ 9)
    (D_split := 70 / 1000) (D' := 122 / 10000)
    he_lo he_hi ht_err (by omega) hx4_lo hx4_Wx (le_rfl) hx4_D hx4_U
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [polyQPrim]) (by norm_num [polyQPrim]) (by norm_num)
  generalize hx5_def : newtonStep60 t60 x4 24 = x5 at hstep5 ⊢
  clear hx5_def
  obtain ⟨hx5_lo, hx5_D, hx5_U, _⟩ := hstep5
  have hx5_Wx : (x5 : ℝ) / 2 ^ 60 ≤ 192 / 100 := by
    have hc : (2 : ℝ) / 10 ^ 9 ≤ 1 / 100 := by norm_num
    linarith
  -- Step 6: n = 28, Wx = 192/100, D = 122/10000, U = 2/10^9 -> D6 = 30/100000, U6 = 5/10^13
  have hstep6 := newtonStep60_contract_quad
    (t60 := t60) (x60 := x5) (n := 28)
    (Wx := 192 / 100) (D := 122 / 10000) (U := 2 / 10 ^ 9) (P := 5 / 10 ^ 13) (D' := 30 / 100000)
    he_lo he_hi ht_err (by omega) hx5_lo hx5_Wx (le_rfl) hx5_D hx5_U
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by norm_num)
    (by norm_num) (by norm_num)
  generalize hx6_def : newtonStep60 t60 x5 28 = x6 at hstep6 ⊢
  clear hx6_def
  obtain ⟨hx6_lo, hx6_D, hx6_U, _⟩ := hstep6
  have hx6_Wx : (x6 : ℝ) / 2 ^ 60 ≤ 192 / 100 := by
    have hc : (5 : ℝ) / 10 ^ 13 ≤ 1 / 100 := by norm_num
    linarith
  -- Step 7: n = 30, Wx = 192/100, D = 30/100000, U = 5/10^13 -> D7 = 181/10^9, U7 = 2/10^14
  have hstep7 := newtonStep60_contract_quad
    (t60 := t60) (x60 := x6) (n := 30)
    (Wx := 192 / 100) (D := 30 / 100000) (U := 5 / 10 ^ 13) (P := 2 / 10 ^ 14) (D' := 181 / 10 ^ 9)
    he_lo he_hi ht_err (by omega) hx6_lo hx6_Wx (le_rfl) hx6_D hx6_U
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by norm_num)
    (by norm_num) (by norm_num)
  generalize hx7_def : newtonStep60 t60 x6 30 = x7 at hstep7 ⊢
  clear hx7_def
  obtain ⟨hx7_lo, hx7_D, hx7_U, _⟩ := hstep7
  have hx7_Wx : (x7 : ℝ) / 2 ^ 60 ≤ 192 / 100 := by
    have hc : (2 : ℝ) / 10 ^ 14 ≤ 1 / 100 := by norm_num
    linarith
  -- Step 8: n = 31, Wx = 192/100, D = 181/10^9, U = 2/10^14 -> D8 = 3/2^45, P8 = 11/10^15
  have hstep8 := newtonStep60_contract_quad
    (t60 := t60) (x60 := x7) (n := 31)
    (Wx := 192 / 100) (D := 181 / 10 ^ 9) (U := 2 / 10 ^ 14) (P := 11 / 10 ^ 15) (D' := 3 / 2 ^ 45)
    he_lo he_hi ht_err (by omega) hx7_lo hx7_Wx (le_rfl) hx7_D hx7_U
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by norm_num)
    (by norm_num) (by norm_num)
  generalize hx8_def : newtonStep60 t60 x7 31 = x8 at hstep8 ⊢
  clear hx8_def
  obtain ⟨_, hx8_D, hx8_U, _⟩ := hstep8
  have hsh8 : ((Nat.shiftLeft x8 36 : ℕ) : ℝ) / 2 ^ 96 = (x8 : ℝ) / 2 ^ 60 := by
    rw [nat_shl_eq, Nat.cast_mul]; push_cast; ring
  rw [hsh8]
  have hc8 : (11 : ℝ) / 10 ^ 15 ≤ 3 / 2 ^ 45 := by norm_num
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private def halfSqrtPiB : B := B.div B.fastSqrtPi B.two

private theorem halfSqrtPiB_props :
    halfSqrtPiB.ok = true ∧
    Nat.blt halfSqrtPiB.R (Nat.shiftLeft 1 26) = true ∧
    B.le B.zero halfSqrtPiB = true ∧
    B.le halfSqrtPiB B.one = true := by
  decide +kernel

private theorem erfInt_diff_ge_div_52 {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 192 / 100) :
    (b - a) / 52 ≤ erfInt_real_aux b - erfInt_real_aux a := by
  let g : ℝ → ℝ := fun s => erfInt_real_aux s - s / 52
  have hg : ∀ s : ℝ, HasDerivAt g (Real.exp (-(s ^ 2)) - 1 / 52) s :=
    fun s => (erfInt_hasDerivAt s).sub ((hasDerivAt_id s).div_const 52)
  have hle := le_of_hasDerivAt_nonneg_off_finset ∅ hab
    (fun s _ => (hg s).continuousAt.continuousWithinAt)
    (fun s hs _ => ⟨_, hg s, by
      have hs_sq : s ^ 2 ≤ 37 / 10 := by nlinarith [ha, hs.1, hs.2, hb]
      have h1 : 1 - s ^ 2 / 32 ≤ Real.exp (-(s ^ 2) / 32) := by
        linarith [Real.add_one_le_exp (-(s ^ 2) / 32)]
      have hpow := pow_le_pow_left₀ (by norm_num)
        ((by linarith : (283 / 320 : ℝ) ≤ 1 - s ^ 2 / 32).trans h1) 32
      have hexp : (Real.exp (-(s ^ 2) / 32)) ^ 32 = Real.exp (-(s ^ 2)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have hlb := (by norm_num : (1 / 52 : ℝ) ≤ (283 / 320 : ℝ) ^ 32).trans (hpow.trans_eq hexp)
      linarith⟩)
  dsimp only [g] at hle
  linarith

theorem B_max_rad_zero {a b : B} (haR : a.R = 0) (hbR : b.R = 0) :
    (B.max a b).ok = band a.ok b.ok ∧
    (B.max a b).R = 2 ∧
    (B.max a b).mid = max a.mid b.mid := by
  have hsh : Nat.add a.R b.R = 0 := by rw [haR, hbR]
  have hm1 : B.natMax (Nat.add a.M b.R) (Nat.add b.M a.R) = B.natMax a.M b.M := by
    rw [haR, hbR]; rfl
  have hm2 : B.natMax (Nat.add a.M a.R) (Nat.add b.M b.R) = B.natMax a.M b.M := by
    rw [haR, hbR]; rfl
  unfold B.max B.maxR
  rw [hm1, hm2, hsh]
  unfold B.fromShifted B.mid
  generalize hm_def : B.natMax a.M b.M = m
  have hdiv : (m + m) / 2 = m := by omega
  simp only [Nat.add_eq, Nat.sub_eq, Nat.add_zero, Nat.sub_zero, Nat.zero_sub,
    Nat.sub_self, nat_shr_eq, pow_one, hdiv, Nat.zero_div]
  refine ⟨trivial, trivial, ?_⟩
  rw [← hm_def]
  unfold B.natMax
  cases hb : Nat.blt a.M b.M
  · have hle : b.M ≤ a.M := Nat.le_of_not_lt (fun h => by rw [Nat.blt_eq.mpr h] at hb; cases hb)
    have hleR : (b.M : ℝ) ≤ a.M := by exact_mod_cast hle
    rw [bsel_false, max_eq_left (div_le_div_of_nonneg_right (by linarith) (by positivity))]
  · have hlt : a.M < b.M := Eq.mp Nat.blt_eq hb
    have hleR : (a.M : ℝ) ≤ b.M := by exact_mod_cast hlt.le
    rw [bsel_true, max_eq_right (div_le_div_of_nonneg_right (by linarith) (by positivity))]

theorem B_min_rad_zero {a b : B} (haR : a.R = 0) (hbR : b.R = 0) :
    (B.min a b).ok = band a.ok b.ok ∧
    (B.min a b).R = 2 ∧
    (B.min a b).mid = min a.mid b.mid := by
  have hsh : Nat.add a.R b.R = 0 := by rw [haR, hbR]
  have hm1 : B.natMin (Nat.add a.M b.R) (Nat.add b.M a.R) = B.natMin a.M b.M := by
    rw [haR, hbR]; rfl
  have hm2 : B.natMin (Nat.add a.M a.R) (Nat.add b.M b.R) = B.natMin a.M b.M := by
    rw [haR, hbR]; rfl
  unfold B.min B.minR
  rw [hm1, hm2, hsh]
  unfold B.fromShifted B.mid
  generalize hm_def : B.natMin a.M b.M = m
  have hdiv : (m + m) / 2 = m := by omega
  simp only [Nat.add_eq, Nat.sub_eq, Nat.add_zero, Nat.sub_zero, Nat.zero_sub,
    Nat.sub_self, nat_shr_eq, pow_one, hdiv, Nat.zero_div]
  refine ⟨trivial, trivial, ?_⟩
  rw [← hm_def]
  unfold B.natMin
  cases hb : Nat.blt a.M b.M
  · have hle : b.M ≤ a.M := Nat.le_of_not_lt (fun h => by rw [Nat.blt_eq.mpr h] at hb; cases hb)
    have hleR : (b.M : ℝ) ≤ a.M := by exact_mod_cast hle
    rw [bsel_false, min_eq_right (div_le_div_of_nonneg_right (by linarith) (by positivity))]
  · have hlt : a.M < b.M := Eq.mp Nat.blt_eq hb
    have hleR : (a.M : ℝ) ≤ b.M := by exact_mod_cast hlt.le
    rw [bsel_true, min_eq_left (div_le_div_of_nonneg_right (by linarith) (by positivity))]

private theorem erfcinv2cStep_eq_narrow {T : B} {g1 g2 pad mLo mHi : ℕ} {eLo eHi : B}
    (hT_ok : T.ok = true)
    (hnarrow : Nat.blt (Nat.shiftLeft 1 50) T.R = false)
    (hpad : Nat.shiftLeft 1 54 = pad)
    (hmLo : B.natMax B.cO (Nat.sub (Nat.add B.cO g1) pad) = mLo)
    (hmHi : B.natMin (Nat.add B.cO (Nat.shiftLeft B.cS 1)) (Nat.add (Nat.add B.cO g1) pad) = mHi)
    (heLo : (⟨mLo, 0, true⟩ : B) = eLo)
    (heHi : (⟨mHi, 0, true⟩ : B) = eHi) :
    erfcinv2cStep T g1 g2 =
      B.hull ⟨mLo, 0, erfcinv2cOk T eLo eHi⟩ ⟨mHi, 0, erfcinv2cOk T eLo eHi⟩ := by
  unfold erfcinv2cStep
  generalize erfcinv2cOk T = okFn
  generalize B.cO = cO_n at hmLo hmHi ⊢
  generalize B.cS = cS_n at hmHi ⊢
  dsimp only []
  rw [hnarrow, bsel_false, bsel_true, hT_ok, hpad, hmLo, hmHi, heLo, heHi]

private theorem natMax_cO_sub_pad_aux {cO_n g1 pad : ℕ} (hle : pad ≤ g1) :
    B.natMax cO_n (Nat.sub (Nat.add cO_n g1) pad) = cO_n + g1 - pad := by
  unfold B.natMax; simp only [Nat.add_eq, Nat.sub_eq]
  cases hb : Nat.blt cO_n (cO_n + g1 - pad)
  · rw [bsel_false]
    have : cO_n + g1 - pad ≤ cO_n := Nat.le_of_not_lt (fun h => by rw [Nat.blt_eq.mpr h] at hb; cases hb)
    omega
  · rfl

private theorem natMin_cO_twoS_add_pad_aux {cO_n cS_n g1 pad : ℕ} (hle : g1 + pad ≤ 2 * cS_n) :
    B.natMin (Nat.add cO_n (Nat.shiftLeft cS_n 1)) (Nat.add (Nat.add cO_n g1) pad) =
      cO_n + g1 + pad := by
  have hsh2 : Nat.shiftLeft cS_n 1 = 2 * cS_n := by rw [nat_shl_eq]; ring
  simp only [Nat.add_eq, hsh2]
  unfold B.natMin
  cases hb : Nat.blt (cO_n + 2 * cS_n) (cO_n + g1 + pad)
  · rfl
  · have : cO_n + 2 * cS_n < cO_n + g1 + pad := Eq.mp Nat.blt_eq hb; omega

private theorem hull_mk_eq_of_ok {mLo mHi : ℕ} {eLo eHi : B} {k : Bool}
    (hk : k = true) (heLo : (⟨mLo, 0, true⟩ : B) = eLo) (heHi : (⟨mHi, 0, true⟩ : B) = eHi) :
    B.hull ⟨mLo, 0, k⟩ ⟨mHi, 0, k⟩ = B.hull eLo eHi := by
  subst hk; subst heLo; subst heHi; rfl

private theorem collar_target_ok_rad {p : B}
    (hp_ok : p.ok = true) (hp_R : p.R = 0)
    (hp_lo : 1 / 256 - 2 / 2 ^ 96 ≤ p.mid)
    (hp_hi : p.mid ≤ 1 / 4 + 2 / 2 ^ 96) :
    (B.mul halfSqrtPiB (B.sub B.one (B.mul B.two p))).ok = true ∧
    (B.mul halfSqrtPiB (B.sub B.one (B.mul B.two p))).rad ≤ 1 / 2 ^ 68 ∧
    Bmem (B.mul halfSqrtPiB (B.sub B.one (B.mul B.two p)))
      ((Real.sqrt Real.pi / 2) * (1 - 2 * p.mid)) := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hc_296 : (2 : ℝ) / 2 ^ 96 ≤ 1 / 1024 := by norm_num
  have hp_rad : p.rad = 0 := by unfold B.rad; rw [hp_R]; simp
  have hp_mem : Bmem p p.mid := Bmem_mid_of_rad_zero
  have hc_lo3 : 3 / 1024 ≤ p.mid := by linarith
  have hc_hi2 : p.mid ≤ 1 / 2 := by linarith
  have hk_ok : halfSqrtPiB.ok = true := halfSqrtPiB_props.1
  have hk_blt : Nat.blt halfSqrtPiB.R (Nat.shiftLeft 1 26) = true := halfSqrtPiB_props.2.1
  have hmem_k : Bmem halfSqrtPiB (Real.sqrt Real.pi / 2) := by
    unfold halfSqrtPiB; rw [B.fastSqrtPi_eq]; exact Bmem_div Bmem_sqrtPi Bmem_two
  have hk_rad : halfSqrtPiB.rad ≤ 1 / 2 ^ 70 := by
    have hlt := Eq.mp Nat.blt_eq hk_blt
    have hR : (halfSqrtPiB.R : ℝ) ≤ 2 ^ 26 := by
      have hc := (Nat.cast_le (α := ℝ)).mpr hlt.le
      rw [nat_shl_eq] at hc; push_cast at hc; linarith
    unfold B.rad
    calc (halfSqrtPiB.R : ℝ) / 2 ^ 96 ≤ 2 ^ 26 / 2 ^ 96 := div_le_div_of_nonneg_right hR hS.le
      _ = 1 / 2 ^ 70 := by norm_num
  have hk_abs : |halfSqrtPiB.mid| + halfSqrtPiB.rad ≤ 2 := by
    have hin := hmem_k hk_ok; unfold Bin at hin
    have htri := abs_le_abs_sub_add halfSqrtPiB.mid (Real.sqrt Real.pi / 2)
    have habs : |Real.sqrt Real.pi / 2| = Real.sqrt Real.pi / 2 := abs_of_nonneg (by positivity)
    rw [habs] at htri
    have hsp : Real.sqrt Real.pi / 2 ≤ 1 := by
      have hpi4 : Real.pi ≤ 2 ^ 2 := by linarith [Real.pi_lt_d20]
      have hsp2 : Real.sqrt Real.pi ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt hpi4
      linarith
    have hc_kr : (1 : ℝ) / 2 ^ 70 ≤ 1 / 4 := by norm_num
    linarith
  have h2_mid : B.two.mid = 2 ∧ B.two.rad = 0 := by
    have hlb := B.two_exact.2.1; have hub := B.two_exact.2.2
    unfold B.lbOf at hlb; unfold B.ubOf at hub
    constructor <;> linarith
  have hp_abs : |p.mid| + p.rad ≤ 1 := by
    rw [hp_rad, abs_of_nonneg (by linarith)]; linarith
  obtain ⟨hp2_ok, hp2_rad⟩ := B_mul_ok_rad (a := B.two) (b := p) (A := 2) (K := 1)
    (by rw [h2_mid.1, h2_mid.2]; norm_num) hp_abs (by norm_num) (by norm_num)
  rw [B.two_exact.1, hp_ok] at hp2_ok; simp only [band] at hp2_ok
  rw [hp_rad, h2_mid.2] at hp2_rad
  have hp2_rad' : (B.mul B.two p).rad ≤ 4 / 2 ^ 96 := by linarith
  have hp2_mem : Bmem (B.mul B.two p) (2 * p.mid) := Bmem_mul Bmem_two hp_mem
  have hp2_mid_le : |(B.mul B.two p).mid| ≤ 2 := by
    have hin := hp2_mem hp2_ok; unfold Bin at hin
    have htri := abs_le_abs_sub_add (B.mul B.two p).mid (2 * p.mid)
    have habs : |2 * p.mid| = 2 * p.mid := abs_of_nonneg (by linarith)
    rw [habs] at htri
    have hc4 : (4 : ℝ) / 2 ^ 96 ≤ 1 / 4 := by norm_num
    linarith
  have h1_mid : B.one.mid = 1 ∧ B.one.rad = 0 := by
    have hlb := B.one_exact.2.1; have hub := B.one_exact.2.2
    unfold B.lbOf at hlb; unfold B.ubOf at hub
    constructor <;> linarith
  obtain ⟨hs_ok, hs_rad⟩ := B_sub_ok_rad (a := B.one) (b := B.mul B.two p)
    (by linarith) (by rw [h1_mid.1]; linarith [abs_one_sub_le (B.mul B.two p).mid])
  rw [B.one_exact.1, hp2_ok] at hs_ok; simp only [band] at hs_ok
  rw [h1_mid.2, zero_add] at hs_rad
  have hs_mem : Bmem (B.sub B.one (B.mul B.two p)) (1 - 2 * p.mid) := Bmem_sub Bmem_one hp2_mem
  have hs_abs : |(B.sub B.one (B.mul B.two p)).mid| + (B.sub B.one (B.mul B.two p)).rad ≤ 2 := by
    have hin := hs_mem hs_ok; unfold Bin at hin
    have htri := abs_le_abs_sub_add (B.sub B.one (B.mul B.two p)).mid (1 - 2 * p.mid)
    have habs : |1 - 2 * p.mid| = 1 - 2 * p.mid := abs_of_nonneg (by linarith)
    rw [habs] at htri
    have hc4 : (4 : ℝ) / 2 ^ 96 ≤ 1 / 8 := by norm_num
    linarith
  obtain ⟨hT_ok, hT_rad_raw⟩ := B_mul_ok_rad (a := halfSqrtPiB) (b := B.sub B.one (B.mul B.two p))
    hk_abs hs_abs (by norm_num) (by norm_num)
  rw [hk_ok, hs_ok] at hT_ok; simp only [band] at hT_ok
  have hT_rad : (B.mul halfSqrtPiB (B.sub B.one (B.mul B.two p))).rad ≤ 1 / 2 ^ 68 := by
    rw [hs_rad] at hT_rad_raw
    have hc : 2 * ((4 : ℝ) / 2 ^ 96) + 2 * (1 / 2 ^ 70) + 4 / 2 ^ 96 ≤ 1 / 2 ^ 68 := by norm_num
    linarith only [hT_rad_raw, hp2_rad', hk_rad, hc]
  exact ⟨hT_ok, hT_rad, Bmem_mul hmem_k hs_mem⟩

private theorem collar_tLo_narrow_acc {T : B} {eStar tStar : ℝ}
    (he_lo : 47 / 100 ≤ eStar) (he_hi : eStar ≤ 191 / 100)
    (ht_lo : 442 / 1000 ≤ tStar) (ht_hi : tStar ≤ 8794 / 10000)
    (ht_spec : erfInt_real_aux eStar = tStar)
    (hT_ok : T.ok = true) (hT_rad : T.rad ≤ 1 / 2 ^ 68) (hT_mem : Bmem T tStar) :
    Nat.blt (Nat.shiftLeft 1 50) T.R = false ∧
    T.lowerBall.ok = true ∧ T.lowerBall.R = 0 ∧ T.lowerBall.mid = T.mid - T.rad ∧
    T.upperBall.ok = true ∧ T.upperBall.R = 0 ∧ T.upperBall.mid = T.mid + T.rad ∧
    |(newtonErfGuess96 T.lowerBall : ℝ) / 2 ^ 96 - eStar| ≤ 3 / 2 ^ 45 := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hT_in : |tStar - T.mid| ≤ T.rad := hT_mem hT_ok
  have hT_narrow : Nat.blt (Nat.shiftLeft 1 50) T.R = false := by
    have hR : (T.R : ℝ) ≤ 2 ^ 28 := by
      have : (T.R : ℝ) / 2 ^ 96 ≤ 2 ^ 28 / 2 ^ 96 := by
        unfold B.rad at hT_rad; exact hT_rad.trans (by norm_num)
      exact (div_le_div_iff_of_pos_right hS).mp this
    have hlt50_R : (T.R : ℝ) < ((Nat.shiftLeft 1 50 : ℕ) : ℝ) := by
      rw [nat_shl_eq, Nat.cast_mul, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
      have : (2 : ℝ) ^ 28 < 1 * 2 ^ 50 := by norm_num
      linarith
    have hlt50 : T.R < Nat.shiftLeft 1 50 := (Nat.cast_lt (α := ℝ)).mp hlt50_R
    cases hb : Nat.blt (Nat.shiftLeft 1 50) T.R
    · rfl
    · exfalso; exact lt_asymm hlt50 (Eq.mp Nat.blt_eq hb)
  have hTR_le_TM : T.R ≤ T.M := by
    have hc_tr : (1 : ℝ) / 2 ^ 68 ≤ 1 / 10 := by norm_num
    have hmid_pos : 0 ≤ T.mid - T.rad := by linarith [(abs_le.mp hT_in).2]
    unfold B.mid B.rad at hmid_pos
    have : 0 ≤ ((T.M : ℝ) - 2 ^ 192 - T.R) / 2 ^ 96 := by linarith
    have hnum := (le_div_iff₀ hS).mp this
    have hc_192 : (0 : ℝ) ≤ 2 ^ 192 := by positivity
    have hR : (T.R : ℝ) ≤ T.M := by linarith
    exact (Nat.cast_le (α := ℝ)).mp hR
  have htLo_R : T.lowerBall.R = 0 := Nat.sub_eq_zero_of_le hTR_le_TM
  have htLo_mid : T.lowerBall.mid = T.mid - T.rad := by
    unfold B.lowerBall B.mid B.rad
    simp only [Nat.sub_eq, Nat.cast_sub hTR_le_TM]; ring
  have htHi_mid : T.upperBall.mid = T.mid + T.rad := by
    unfold B.upperBall B.mid B.rad
    simp only [Nat.add_eq, Nat.cast_add]; ring
  have htLo_err : |T.lowerBall.mid - erfInt_real_aux eStar| ≤ 1 / 2 ^ 64 := by
    rw [htLo_mid, ht_spec]
    have h1 := (abs_le.mp hT_in).1; have h2 := (abs_le.mp hT_in).2
    have hr0 : 0 ≤ T.rad := B_rad_nonneg T
    have hc_64 : 2 * ((1 : ℝ) / 2 ^ 68) ≤ 1 / 2 ^ 64 := by norm_num
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hg1_acc := newtonErfGuess96_acc htLo_R he_lo he_hi
    (ht_spec.symm ▸ ht_lo) (ht_spec.symm ▸ ht_hi) htLo_err
  exact ⟨hT_narrow, hT_ok, htLo_R, htLo_mid, hT_ok, rfl, htHi_mid, hg1_acc⟩

private theorem erfcinv2cStep_collar_ok_rad {T : B} {g1 g2 : ℕ} {eStar tStar : ℝ}
    (he_lo : 47 / 100 ≤ eStar) (he_hi : eStar ≤ 191 / 100)
    (ht_spec : erfInt_real_aux eStar = tStar)
    (hT_ok : T.ok = true) (hT_rad : T.rad ≤ 1 / 2 ^ 68) (hT_in : |tStar - T.mid| ≤ T.rad)
    (hT_narrow : Nat.blt (Nat.shiftLeft 1 50) T.R = false)
    (htLo_ok : T.lowerBall.ok = true) (htLo_R : T.lowerBall.R = 0)
    (htLo_mid : T.lowerBall.mid = T.mid - T.rad)
    (htHi_ok : T.upperBall.ok = true) (htHi_R : T.upperBall.R = 0)
    (htHi_mid : T.upperBall.mid = T.mid + T.rad)
    (hg1_acc : |(g1 : ℝ) / 2 ^ 96 - eStar| ≤ 3 / 2 ^ 45) :
    (erfcinv2cStep T g1 g2).ok = true ∧
    (erfcinv2cStep T g1 g2).rad ≤ 1 / 2 ^ 41 ∧
    |(erfcinv2cStep T g1 g2).mid| + (erfcinv2cStep T g1 g2).rad ≤ 2 := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  generalize hpad_def : Nat.shiftLeft 1 54 = pad
  generalize hmLo_def : B.natMax B.cO (Nat.sub (Nat.add B.cO g1) pad) = mLo
  generalize hmHi_def : B.natMin (Nat.add B.cO (Nat.shiftLeft B.cS 1)) (Nat.add (Nat.add B.cO g1) pad) = mHi
  generalize heLo_def : (⟨mLo, 0, true⟩ : B) = eLo
  generalize heHi_def : (⟨mHi, 0, true⟩ : B) = eHi
  have hstep_eq : erfcinv2cStep T g1 g2 =
      B.hull ⟨mLo, 0, erfcinv2cOk T eLo eHi⟩ ⟨mHi, 0, erfcinv2cOk T eLo eHi⟩ :=
    erfcinv2cStep_eq_narrow hT_ok hT_narrow hpad_def hmLo_def hmHi_def heLo_def heHi_def
  have heLo_ok : eLo.ok = true := by rw [← heLo_def]
  have heHi_ok : eHi.ok = true := by rw [← heHi_def]
  have heLo_R : eLo.R = 0 := by rw [← heLo_def]
  have heHi_R : eHi.R = 0 := by rw [← heHi_def]
  have heLo_M : eLo.M = mLo := by rw [← heLo_def]
  have heHi_M : eHi.M = mHi := by rw [← heHi_def]
  have hpad_R : (pad : ℝ) / 2 ^ 96 = 8 / 2 ^ 45 := by
    rw [← hpad_def, nat_shl_eq, Nat.cast_mul, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]; norm_num
  have hpad_le_g1 : pad ≤ g1 := by
    have h1 : (pad : ℝ) / 2 ^ 96 ≤ (g1 : ℝ) / 2 ^ 96 := by
      rw [hpad_R]
      have hlo := (abs_le.mp hg1_acc).1
      have hc : (11 : ℝ) / 2 ^ 45 ≤ 47 / 100 := by norm_num
      linarith
    exact (Nat.cast_le (α := ℝ)).mp ((div_le_div_iff_of_pos_right hS).mp h1)
  have hg1_pad_le : g1 + pad ≤ 2 * B.cS := by
    have h1 : ((g1 : ℝ) + pad) / 2 ^ 96 ≤ 2 := by
      rw [add_div, hpad_R]
      have hhi := (abs_le.mp hg1_acc).2
      have hc : (11 : ℝ) / 2 ^ 45 ≤ 9 / 100 := by norm_num
      linarith
    have h2 : ((g1 + pad : ℕ) : ℝ) ≤ ((2 * B.cS : ℕ) : ℝ) := by
      push_cast; rw [cS_eq]; linarith [(div_le_iff₀ hS).mp h1]
    exact (Nat.cast_le (α := ℝ)).mp h2
  have hmLo_eq : mLo = B.cO + g1 - pad :=
    hmLo_def.symm.trans (natMax_cO_sub_pad_aux hpad_le_g1)
  have hmHi_eq : mHi = B.cO + g1 + pad :=
    hmHi_def.symm.trans (natMin_cO_twoS_add_pad_aux hg1_pad_le)
  clear hmLo_def hmHi_def hg1_pad_le
  have heLo_mid : eLo.mid = (g1 : ℝ) / 2 ^ 96 - 8 / 2 ^ 45 := by
    unfold B.mid; rw [heLo_M, hmLo_eq]
    have hle : pad ≤ B.cO + g1 := Nat.le_trans hpad_le_g1 (Nat.le_add_left g1 B.cO)
    rw [Nat.cast_sub hle, Nat.cast_add, cO_eq, ← hpad_R]; ring
  have heHi_mid : eHi.mid = (g1 : ℝ) / 2 ^ 96 + 8 / 2 ^ 45 := by
    unfold B.mid; rw [heHi_M, hmHi_eq, Nat.cast_add, Nat.cast_add, cO_eq, ← hpad_R]; ring
  have heLo_bounds : 1 / 4 ≤ eLo.mid ∧ eLo.mid ≤ eStar - 5 / 2 ^ 45 := by
    rw [heLo_mid]
    have h1 := (abs_le.mp hg1_acc).1; have h2 := (abs_le.mp hg1_acc).2
    have hc : (11 : ℝ) / 2 ^ 45 ≤ 22 / 100 := by norm_num
    exact ⟨by linarith, by linarith⟩
  have heHi_bounds : eStar + 5 / 2 ^ 45 ≤ eHi.mid ∧ eHi.mid ≤ 192 / 100 := by
    rw [heHi_mid]
    have h1 := (abs_le.mp hg1_acc).1; have h2 := (abs_le.mp hg1_acc).2
    have hc : (11 : ℝ) / 2 ^ 45 ≤ 1 / 100 := by norm_num
    exact ⟨by linarith, by linarith⟩
  have hc_545 : (0 : ℝ) ≤ 5 / 2 ^ 45 := by positivity
  have heLo_rad : eLo.rad = 0 := by unfold B.rad; rw [heLo_R]; simp
  have heHi_rad : eHi.rad = 0 := by unfold B.rad; rw [heHi_R]; simp
  have hchk1 : B.nonneg eLo = true :=
    nonneg_of_zero_le heLo_ok (by unfold B.lbOf; rw [heLo_rad]; linarith [heLo_bounds.1])
  have hchk2 : B.le eLo eHi = true :=
    le_true_of_ubOf_le_lbOf heLo_ok heHi_ok (by
      unfold B.ubOf B.lbOf; rw [heLo_rad, heHi_rad]
      linarith [hc_545, heLo_bounds.2, heHi_bounds.1])
  have hchk3 : B.le eHi B.two = true :=
    le_true_of_ubOf_le_lbOf heHi_ok B.two_exact.1
      (by unfold B.ubOf; rw [B.two_exact.2.1, heHi_rad]; linarith [heHi_bounds.2])
  obtain ⟨herfLo_ok, herfLo_rad⟩ := erfInt32_ok_rad (eB := eLo) heLo_ok heLo_R
    heLo_bounds.1 (by linarith [hc_545, heLo_bounds.2])
  obtain ⟨herfHi_ok, herfHi_rad⟩ := erfInt32_ok_rad (eB := eHi) heHi_ok heHi_R
    (by linarith [hc_545, heHi_bounds.1]) (by linarith [heHi_bounds.2])
  have hchk4 : B.le (erfInt32 eLo) T.lowerBall = true := by
    refine le_true_of_ubOf_le_lbOf herfLo_ok htLo_ok ?_
    have hin := (Bmem_erfInt32_aux (eB := eLo) Bmem_mid_of_rad_zero) herfLo_ok
    unfold Bin at hin
    have hgap := erfInt_diff_ge_div_52 (a := eLo.mid) (b := eStar)
      (by linarith [heLo_bounds.1]) (by linarith [hc_545, heLo_bounds.2]) (by linarith)
    have hgap5 : (5 / 2 ^ 45 : ℝ) / 52 ≤ (eStar - eLo.mid) / 52 :=
      div_le_div_of_nonneg_right (by linarith [heLo_bounds.2]) (by norm_num)
    have htLo_rad : T.lowerBall.rad = 0 := by unfold B.rad; rw [htLo_R]; simp
    unfold B.ubOf B.lbOf
    rw [htLo_rad, htLo_mid]
    have h1 := (abs_le.mp hin).1; have h2 := (abs_le.mp hT_in).2
    have hc_gap : 2 * ((3 : ℝ) / 2 ^ 51) + 1 / 2 ^ 68 ≤ (5 / 2 ^ 45) / 52 := by norm_num
    linarith only [h1, h2, herfLo_rad, hT_rad, hgap, hgap5, hc_gap, ht_spec]
  have hchk5 : B.le T.upperBall (erfInt32 eHi) = true := by
    refine le_true_of_ubOf_le_lbOf htHi_ok herfHi_ok ?_
    have hin := (Bmem_erfInt32_aux (eB := eHi) Bmem_mid_of_rad_zero) herfHi_ok
    unfold Bin at hin
    have hgap := erfInt_diff_ge_div_52 (a := eStar) (b := eHi.mid)
      (by linarith) (by linarith [hc_545, heHi_bounds.1]) heHi_bounds.2
    have hgap5 : (5 / 2 ^ 45 : ℝ) / 52 ≤ (eHi.mid - eStar) / 52 :=
      div_le_div_of_nonneg_right (by linarith [heHi_bounds.1]) (by norm_num)
    have htHi_rad : T.upperBall.rad = 0 := by unfold B.rad; rw [htHi_R]; simp
    unfold B.ubOf B.lbOf
    rw [htHi_rad, htHi_mid]
    have h1 := (abs_le.mp hin).2; have h2 := (abs_le.mp hT_in).1
    have hc_gap : 2 * ((3 : ℝ) / 2 ^ 51) + 1 / 2 ^ 68 ≤ (5 / 2 ^ 45) / 52 := by norm_num
    linarith only [h1, h2, herfHi_rad, hT_rad, hgap, hgap5, hc_gap, ht_spec]
  have hokBracket : erfcinv2cOk T eLo eHi = true :=
    band_eq_true_iff.mpr ⟨band_eq_true_iff.mpr ⟨hchk1, hchk2⟩,
      band_eq_true_iff.mpr ⟨hchk3, band_eq_true_iff.mpr ⟨hchk4, hchk5⟩⟩⟩
  have hmLo_le_mHi : eLo.M ≤ eHi.M := by
    rw [heLo_M, heHi_M, hmLo_eq, hmHi_eq]
    exact (Nat.sub_le (B.cO + g1) pad).trans (Nat.le_add_right (B.cO + g1) pad)
  have heB_eq : erfcinv2cStep T g1 g2 = B.hull eLo eHi :=
    hstep_eq.trans (hull_mk_eq_of_ok hokBracket heLo_def heHi_def)
  obtain ⟨heB_ok, heB_rad, heB_lb, heB_ub⟩ :=
    B_hull_rad_zero_ok_rad (a := eLo) (b := eHi) heLo_R heHi_R hmLo_le_mHi
  rw [heLo_ok, heHi_ok] at heB_ok; simp only [band] at heB_ok
  generalize heB_def : erfcinv2cStep T g1 g2 = eB at heB_eq ⊢
  clear heB_def hstep_eq hokBracket
  rw [← heB_eq] at heB_ok heB_rad heB_lb heB_ub
  have heB_rad_41 : eB.rad ≤ 1 / 2 ^ 41 := by
    rw [heLo_mid, heHi_mid] at heB_rad
    have hdiff : ((g1 : ℝ) / 2 ^ 96 + 8 / 2 ^ 45 - ((g1 : ℝ) / 2 ^ 96 - 8 / 2 ^ 45)) / 2 = 8 / 2 ^ 45 := by ring
    rw [hdiff] at heB_rad
    have hc : (8 : ℝ) / 2 ^ 45 + 3 / 2 ^ 96 ≤ 1 / 2 ^ 41 := by norm_num
    linarith only [heB_rad, hc]
  have heB_abs2 : |eB.mid| + eB.rad ≤ 2 := by
    unfold B.lbOf at heB_lb
    unfold B.ubOf at heB_ub
    have hc3 : (3 : ℝ) / 2 ^ 96 ≤ 1 / 100 := by norm_num
    have heB_rad_nn : 0 ≤ eB.rad := B_rad_nonneg eB
    rw [abs_of_nonneg (by linarith only [heLo_bounds.1, heB_lb, hc3, heB_rad_nn])]
    linarith only [heHi_bounds.2, heB_ub, hc3]
  exact ⟨heB_ok, heB_rad_41, heB_abs2⟩

theorem YValLeft_ok_invV_near_collar {p : B}
    (hp_ok : p.ok = true) (hp_R : p.R = 0)
    (hp_lo : 1 / 256 - 2 / 2 ^ 96 ≤ p.mid)
    (hp_hi : p.mid ≤ 1 / 4 + 2 / 2 ^ 96) :
    (YValLeft p).ok = true ∧ B.invV (YValLeft p) = true := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hc_296 : (2 : ℝ) / 2 ^ 96 ≤ 1 / 1024 := by norm_num
  have hp_mem : Bmem p p.mid := Bmem_mid_of_rad_zero
  have hc_lo3 : 3 / 1024 ≤ p.mid := by linarith
  have hc_hi2 : p.mid ≤ 1 / 2 := by linarith
  have hneq_half : B.exactEq p B.half = false := by
    cases heq : B.exactEq p B.half
    · rfl
    · exfalso; have := B.exactEq_sound heq hp_mem Bmem_half; linarith
  obtain ⟨he_lo, he_hi, ht_lo, ht_hi⟩ := e_ext_collar_bounds hp_lo hp_hi
  have ht_spec : erfInt_real_aux (e_ext p.mid) = (Real.sqrt Real.pi / 2) * (1 - 2 * p.mid) :=
    (e_ext_spec hc_lo3 (by linarith)).2
  generalize heStar_def : e_ext p.mid = eStar at he_lo he_hi ht_spec
  generalize htStar_def : (Real.sqrt Real.pi / 2) * (1 - 2 * p.mid) = tStar at ht_lo ht_hi ht_spec
  obtain ⟨hT_ok, hT_rad, hT_mem_raw⟩ := collar_target_ok_rad hp_ok hp_R hp_lo hp_hi
  rw [htStar_def] at hT_mem_raw
  have hy_eq_raw : YValLeft p =
      expNeg32 (B.sq (erfcinv2cStep (B.mul halfSqrtPiB (B.sub B.one (B.mul B.two p)))
        (newtonErfGuess96 (B.mul halfSqrtPiB (B.sub B.one (B.mul B.two p))).lowerBall)
        (newtonErfGuess96 (B.mul halfSqrtPiB (B.sub B.one (B.mul B.two p))).upperBall))) := by
    unfold YValLeft
    rw [hneq_half, bsel_false, erfcinv2c_eq_step, hneq_half, bsel_false]
    rfl
  generalize hT_def : B.mul halfSqrtPiB (B.sub B.one (B.mul B.two p)) = T at hT_ok hT_rad hT_mem_raw hy_eq_raw
  clear hT_def
  obtain ⟨hT_narrow, htLo_ok, htLo_R, htLo_mid, htHi_ok, htHi_R, htHi_mid, hg1_acc⟩ :=
    collar_tLo_narrow_acc he_lo he_hi ht_lo ht_hi ht_spec hT_ok hT_rad hT_mem_raw
  generalize hg1_def : newtonErfGuess96 T.lowerBall = g1 at hg1_acc hy_eq_raw
  generalize hg2_def : newtonErfGuess96 T.upperBall = g2 at hy_eq_raw
  clear hg1_def hg2_def
  obtain ⟨heB_ok, heB_rad_41, heB_abs2⟩ :=
    erfcinv2cStep_collar_ok_rad (g1 := g1) (g2 := g2) he_lo he_hi ht_spec
      hT_ok hT_rad (hT_mem_raw hT_ok) hT_narrow htLo_ok htLo_R htLo_mid htHi_ok htHi_R htHi_mid hg1_acc
  have heB_mem_raw : Bmem (erfcinv2cStep T g1 g2) eStar := by
    rw [← heStar_def]
    exact Bmem_erfcinv2cStep g1 g2 (htStar_def ▸ hT_mem_raw) hc_lo3 hc_hi2
  generalize heB_def : erfcinv2cStep T g1 g2 = eB at heB_ok heB_rad_41 heB_abs2 heB_mem_raw hy_eq_raw
  clear heB_def
  obtain ⟨hu_ok, hu_rad⟩ := B_sq_ok_rad (a := eB) (K := 2) heB_abs2
  rw [heB_ok] at hu_ok
  have hu_mem : Bmem (B.sq eB) (eStar ^ 2) := Bmem_sq heB_mem_raw
  generalize huB_def : B.sq eB = uB at hu_ok hu_rad hu_mem hy_eq_raw
  clear huB_def
  have hu_rad_38 : uB.rad ≤ 1 / 2 ^ 38 := by
    have hc : 4 * ((1 : ℝ) / 2 ^ 41) + 4 / 2 ^ 96 ≤ 1 / 2 ^ 38 := by norm_num
    linarith only [hu_rad, heB_rad_41, hc]
  have hu_in := hu_mem hu_ok; unfold Bin at hu_in
  have heStar_sq_lo : 1 / 5 ≤ eStar ^ 2 := by nlinarith only [he_lo]
  have heStar_sq_hi : eStar ^ 2 ≤ 37 / 10 := by nlinarith only [he_lo, he_hi]
  have hc_u38 : 2 * ((1 : ℝ) / 2 ^ 38) ≤ 1 / 10 := by norm_num
  have hu_lb : 0 ≤ uB.lbOf := by
    unfold B.lbOf; have h := (abs_le.mp hu_in).2; linarith only [h, heStar_sq_lo, hu_rad_38, hc_u38]
  have hu_ub : uB.ubOf ≤ 4 := by
    unfold B.ubOf; have h := (abs_le.mp hu_in).1; linarith only [h, heStar_sq_hi, hu_rad_38, hc_u38]
  obtain ⟨hexp_ok, hexp_rad⟩ := expNeg32_ok_rad hu_ok hu_mem hu_lb hu_ub
    (hu_rad_38.trans (by norm_num))
  rw [← hy_eq_raw] at hexp_ok hexp_rad
  have hy_mem : Bmem (YValLeft p) (Y_ext p.mid) := YValLeft_ext_sound hp_mem hc_lo3 hc_hi2
  generalize hyB_def : YValLeft p = yB at hexp_ok hexp_rad hy_mem ⊢
  clear hyB_def hy_eq_raw
  refine ⟨hexp_ok, ?_⟩
  have hy_rad : yB.rad ≤ 1 / 2 ^ 13 := by
    have hc : (2 : ℝ) ^ 46 / 2 ^ 96 + 2 ^ 24 * (1 / 2 ^ 38) + 2 ^ 30 / 2 ^ 96 ≤ 1 / 2 ^ 13 := by norm_num
    linarith only [hexp_rad, hu_rad_38, hc]
  have hy_in := hy_mem hexp_ok; unfold Bin at hy_in
  have hy_val_lb : 1 / 64 ≤ Y_ext p.mid := by
    unfold Y_ext; rw [heStar_def]; exact exp_neg_ge_of_le_37_10 heStar_sq_hi
  have hc13 : (1 : ℝ) / 2 ^ 13 ≤ 1 / 256 := by norm_num
  have hmid_pos : 1 / 128 ≤ yB.mid := by
    have h := (abs_le.mp hy_in).2; linarith only [h, hy_val_lb, hy_rad, hc13]
  have hy_rad_lt : yB.rad < |yB.mid| := by
    rw [abs_of_nonneg (by linarith only [hmid_pos])]
    linarith only [hy_rad, hc13, hmid_pos]
  rw [← am_eq_abs_mid] at hy_rad_lt
  unfold B.rad at hy_rad_lt
  have hlt_R : (yB.R : ℝ) < B.am yB :=
    (div_lt_div_iff_of_pos_right hS).mp hy_rad_lt
  have hlt_nat : yB.R < B.am yB := (Nat.cast_lt (α := ℝ)).mp hlt_R
  exact Nat.blt_eq.mpr hlt_nat

end
end YuHalf.Profile.NewtonOk

theorem solution :
    (∀ {a b : B} (haR : a.R = 0) (hbR : b.R = 0), (B.max a b).ok = band a.ok b.ok ∧
    (B.max a b).R = 2 ∧
    (B.max a b).mid = max a.mid b.mid) ∧
    (∀ {a b : B} (haR : a.R = 0) (hbR : b.R = 0), (B.min a b).ok = band a.ok b.ok ∧
    (B.min a b).R = 2 ∧
    (B.min a b).mid = min a.mid b.mid) ∧
    (∀ {p : B}
    (hp_ok : p.ok = true) (hp_R : p.R = 0)
    (hp_lo : 1 / 256 - 2 / 2 ^ 96 ≤ p.mid)
    (hp_hi : p.mid ≤ 1 / 4 + 2 / 2 ^ 96), (YValLeft p).ok = true ∧ B.invV (YValLeft p) = true) := ⟨@YuHalf.Profile.NewtonOk.B_max_rad_zero, @YuHalf.Profile.NewtonOk.B_min_rad_zero, @YuHalf.Profile.NewtonOk.YValLeft_ok_invV_near_collar⟩
