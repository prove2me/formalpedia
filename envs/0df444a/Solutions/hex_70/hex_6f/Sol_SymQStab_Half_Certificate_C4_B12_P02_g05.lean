-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B12_P02_g05
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:33:45.985455+00:00
-- url     : https://prove2.me/submissions/555c087c-76af-4791-a1a9-20ff45a9dcc8

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Split the upstream replay at complete witness trees. Imports use registered Prove2Me modules.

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
import Definitions.hex_b9.hex_4d.Def_YuHalf_Cert_Data_C4_B12_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast

private theorem c4_B12_sub_82_p0 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36597216 47696385) (.lf 41455254 54011834)) (.spT (.lf 36650825 47626409) (.lf 41515979 53951109))) (.spC (.spT (.lf 36704618 47657758) (.lf 41576913 53910536)) (.spT (.lf 36758411 47607972) (.lf 41637846 53869914)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_82_p1 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36812143 47537805) (.lf 41698711 53808900)) (.spT (.lf 36866120 47487849) (.lf 41759853 53768139))) (.spC (.spT (.lf 36920202 47437735) (.lf 41821114 53727238)) (.spT (.lf 36992382 47404998) (.lf 41902876 53706798)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_82_p2 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37046594 47354487) (.lf 41964284 53665522)) (.spT (.lf 37119022 47301128) (.lf 42046326 53624502))) (.spC (.spT (.lf 37173404 47250793) (.lf 42107927 53583431)) (.spT (.lf 37163677 47217832) (.lf 42190249 53562850)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_82_p3 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37218312 47187883) (.lf 42252274 53542229)) (.spT (.lf 37291111 47134131) (.lf 42334919 53500906))) (.spC (.spT (.lf 37363909 47101001) (.lf 42417564 53480205)) (.spT (.lf 37418695 47070915) (.lf 42479760 53459473)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_82_p4 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37490479 47036264) (.lf 42561253 53437077)) (.spT (.lf 37563774 47002948) (.lf 42644462 53416275))) (.spC (.spT (.lf 37553760 47053060) (.lf 42727833 53395473)) (.spT (.lf 37627179 47019777) (.lf 42811368 53374589)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_82_p5 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37700742 47007353) (.lf 42895067 53374589)) (.spT (.lf 37774448 46973939) (.lf 42978928 53353624))) (.spC (.spT (.lf 37848299 46940419) (.lf 43062954 53332576)) (.spT (.lf 37922294 46927922) (.lf 43147143 53332576)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_82_p6 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38014618 46912051) (.lf 43252187 53332297)) (.spT (.lf 38088938 46878359) (.lf 43336747 53311157))) (.spC (.spT (.lf 38163403 46865783) (.lf 43421472 53311157)) (.spT (.lf 38256667 46850032) (.lf 43527585 53311157)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_82_p7 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38331562 46837424) (.lf 43612799 53311199)) (.spT (.lf 38406501 46803451) (.lf 43698064 53289883))) (.spC (.spT (.lf 38500341 46787603) (.lf 43804832 53289883)) (.spT (.lf 38575610 46774891) (.lf 43890472 53289883)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_82 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 36597216 47696385) (.lf 41455254 54011834)) (.spT (.lf 36650825 47626409) (.lf 41515979 53951109))) (.spC (.spT (.lf 36704618 47657758) (.lf 41576913 53910536)) (.spT (.lf 36758411 47607972) (.lf 41637846 53869914)))) (.spC (.spC (.spT (.lf 36812143 47537805) (.lf 41698711 53808900)) (.spT (.lf 36866120 47487849) (.lf 41759853 53768139))) (.spC (.spT (.lf 36920202 47437735) (.lf 41821114 53727238)) (.spT (.lf 36992382 47404998) (.lf 41902876 53706798))))) (.spC (.spC (.spC (.spT (.lf 37046594 47354487) (.lf 41964284 53665522)) (.spT (.lf 37119022 47301128) (.lf 42046326 53624502))) (.spC (.spT (.lf 37173404 47250793) (.lf 42107927 53583431)) (.spT (.lf 37163677 47217832) (.lf 42190249 53562850)))) (.spC (.spC (.spT (.lf 37218312 47187883) (.lf 42252274 53542229)) (.spT (.lf 37291111 47134131) (.lf 42334919 53500906))) (.spC (.spT (.lf 37363909 47101001) (.lf 42417564 53480205)) (.spT (.lf 37418695 47070915) (.lf 42479760 53459473)))))) (.spC (.spC (.spC (.spC (.spT (.lf 37490479 47036264) (.lf 42561253 53437077)) (.spT (.lf 37563774 47002948) (.lf 42644462 53416275))) (.spC (.spT (.lf 37553760 47053060) (.lf 42727833 53395473)) (.spT (.lf 37627179 47019777) (.lf 42811368 53374589)))) (.spC (.spC (.spT (.lf 37700742 47007353) (.lf 42895067 53374589)) (.spT (.lf 37774448 46973939) (.lf 42978928 53353624))) (.spC (.spT (.lf 37848299 46940419) (.lf 43062954 53332576)) (.spT (.lf 37922294 46927922) (.lf 43147143 53332576))))) (.spC (.spC (.spC (.spT (.lf 38014618 46912051) (.lf 43252187 53332297)) (.spT (.lf 38088938 46878359) (.lf 43336747 53311157))) (.spC (.spT (.lf 38163403 46865783) (.lf 43421472 53311157)) (.spT (.lf 38256667 46850032) (.lf 43527585 53311157)))) (.spC (.spC (.spT (.lf 38331562 46837424) (.lf 43612799 53311199)) (.spT (.lf 38406501 46803451) (.lf 43698064 53289883))) (.spC (.spT (.lf 38500341 46787603) (.lf 43804832 53289883)) (.spT (.lf 38575610 46774891) (.lf 43890472 53289883))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) c4_B12_sub_82_p0 c4_B12_sub_82_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) c4_B12_sub_82_p2 c4_B12_sub_82_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) c4_B12_sub_82_p4 c4_B12_sub_82_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) c4_B12_sub_82_p6 c4_B12_sub_82_p7)))

private theorem c4_B12_sub_83_p0 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 60657792 78979752) (.lf 70264230 91605356)) (.spT (.lf 60954843 79124917) (.lf 70608325 91536537))) (.spC (.spT (.lf 61222975 79070050) (.lf 70918922 91536267)) (.spT (.lf 61522647 79009031) (.lf 71266053 91536267)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_83_p1 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 61793557 78953187) (.lf 71579867 91535586)) (.spT (.lf 61815192 78926623) (.lf 71930405 91570639))) (.spC (.spT (.lf 62117618 78900161) (.lf 72282319 91606037)) (.spT (.lf 62452238 78867114) (.lf 72671695 91641435)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_83_p2 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 62758194 78837541) (.lf 73027716 91674445)) (.spT (.lf 63096099 78839915) (.lf 73420915 91745935))) (.spC (.spT (.lf 63404612 78849003) (.lf 73779912 91818128)) (.spT (.lf 63922163 78989999) (.lf 74213486 91890390)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_83_p3 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64233896 79143879) (.lf 74575408 91961527)) (.spT (.lf 64464493 79141599) (.lf 75013229 92034497))) (.spC (.spT (.lf 64780254 79225677) (.lf 75380659 92181728)) (.spT (.lf 65160941 79223370) (.lf 75823641 92255558)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_83 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 60657792 78979752) (.lf 70264230 91605356)) (.spT (.lf 60954843 79124917) (.lf 70608325 91536537))) (.spC (.spT (.lf 61222975 79070050) (.lf 70918922 91536267)) (.spT (.lf 61522647 79009031) (.lf 71266053 91536267)))) (.spC (.spC (.spT (.lf 61793557 78953187) (.lf 71579867 91535586)) (.spT (.lf 61815192 78926623) (.lf 71930405 91570639))) (.spC (.spT (.lf 62117618 78900161) (.lf 72282319 91606037)) (.spT (.lf 62452238 78867114) (.lf 72671695 91641435))))) (.spC (.spC (.spC (.spT (.lf 62758194 78837541) (.lf 73027716 91674445)) (.spT (.lf 63096099 78839915) (.lf 73420915 91745935))) (.spC (.spT (.lf 63404612 78849003) (.lf 73779912 91818128)) (.spT (.lf 63922163 78989999) (.lf 74213486 91890390)))) (.spC (.spC (.spT (.lf 64233896 79143879) (.lf 74575408 91961527)) (.spT (.lf 64464493 79141599) (.lf 75013229 92034497))) (.spC (.spT (.lf 64780254 79225677) (.lf 75380659 92181728)) (.spT (.lf 65160941 79223370) (.lf 75823641 92255558)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) c4_B12_sub_83_p0 c4_B12_sub_83_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) c4_B12_sub_83_p2 c4_B12_sub_83_p3))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 36597216 47696385) (.lf 41455254 54011834)) (.spT (.lf 36650825 47626409) (.lf 41515979 53951109))) (.spC (.spT (.lf 36704618 47657758) (.lf 41576913 53910536)) (.spT (.lf 36758411 47607972) (.lf 41637846 53869914)))) (.spC (.spC (.spT (.lf 36812143 47537805) (.lf 41698711 53808900)) (.spT (.lf 36866120 47487849) (.lf 41759853 53768139))) (.spC (.spT (.lf 36920202 47437735) (.lf 41821114 53727238)) (.spT (.lf 36992382 47404998) (.lf 41902876 53706798))))) (.spC (.spC (.spC (.spT (.lf 37046594 47354487) (.lf 41964284 53665522)) (.spT (.lf 37119022 47301128) (.lf 42046326 53624502))) (.spC (.spT (.lf 37173404 47250793) (.lf 42107927 53583431)) (.spT (.lf 37163677 47217832) (.lf 42190249 53562850)))) (.spC (.spC (.spT (.lf 37218312 47187883) (.lf 42252274 53542229)) (.spT (.lf 37291111 47134131) (.lf 42334919 53500906))) (.spC (.spT (.lf 37363909 47101001) (.lf 42417564 53480205)) (.spT (.lf 37418695 47070915) (.lf 42479760 53459473)))))) (.spC (.spC (.spC (.spC (.spT (.lf 37490479 47036264) (.lf 42561253 53437077)) (.spT (.lf 37563774 47002948) (.lf 42644462 53416275))) (.spC (.spT (.lf 37553760 47053060) (.lf 42727833 53395473)) (.spT (.lf 37627179 47019777) (.lf 42811368 53374589)))) (.spC (.spC (.spT (.lf 37700742 47007353) (.lf 42895067 53374589)) (.spT (.lf 37774448 46973939) (.lf 42978928 53353624))) (.spC (.spT (.lf 37848299 46940419) (.lf 43062954 53332576)) (.spT (.lf 37922294 46927922) (.lf 43147143 53332576))))) (.spC (.spC (.spC (.spT (.lf 38014618 46912051) (.lf 43252187 53332297)) (.spT (.lf 38088938 46878359) (.lf 43336747 53311157))) (.spC (.spT (.lf 38163403 46865783) (.lf 43421472 53311157)) (.spT (.lf 38256667 46850032) (.lf 43527585 53311157)))) (.spC (.spC (.spT (.lf 38331562 46837424) (.lf 43612799 53311199)) (.spT (.lf 38406501 46803451) (.lf 43698064 53289883))) (.spC (.spT (.lf 38500341 46787603) (.lf 43804832 53289883)) (.spT (.lf 38575610 46774891) (.lf 43890472 53289883))))))) = true) ∧
    (evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 60657792 78979752) (.lf 70264230 91605356)) (.spT (.lf 60954843 79124917) (.lf 70608325 91536537))) (.spC (.spT (.lf 61222975 79070050) (.lf 70918922 91536267)) (.spT (.lf 61522647 79009031) (.lf 71266053 91536267)))) (.spC (.spC (.spT (.lf 61793557 78953187) (.lf 71579867 91535586)) (.spT (.lf 61815192 78926623) (.lf 71930405 91570639))) (.spC (.spT (.lf 62117618 78900161) (.lf 72282319 91606037)) (.spT (.lf 62452238 78867114) (.lf 72671695 91641435))))) (.spC (.spC (.spC (.spT (.lf 62758194 78837541) (.lf 73027716 91674445)) (.spT (.lf 63096099 78839915) (.lf 73420915 91745935))) (.spC (.spT (.lf 63404612 78849003) (.lf 73779912 91818128)) (.spT (.lf 63922163 78989999) (.lf 74213486 91890390)))) (.spC (.spC (.spT (.lf 64233896 79143879) (.lf 74575408 91961527)) (.spT (.lf 64464493 79141599) (.lf 75013229 92034497))) (.spC (.spT (.lf 64780254 79225677) (.lf 75380659 92181728)) (.spT (.lf 65160941 79223370) (.lf 75823641 92255558)))))) = true) :=
  ⟨c4_B12_sub_82, c4_B12_sub_83⟩
