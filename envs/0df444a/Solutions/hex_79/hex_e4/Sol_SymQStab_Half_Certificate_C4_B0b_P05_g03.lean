-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P05_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:20:08.280007+00:00
-- url     : https://prove2.me/submissions/f829bdd0-a48b-40d8-997d-2868def7ed88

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
import Definitions.hex_f7.hex_7c.Def_YuHalf_Cert_Data_C4_B0b_Base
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

private theorem c4_B0b_sub_95_p0 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423213894801925010013972120731648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13061694 13061694) (.lf 15681941 15681941)) (.spT (.lf 13032927 13032927) (.lf 15651500 15651500))) (.spC (.spT (.lf 18302188 18302188) (.lf 19461115 19758704)) (.spT (.lf 18270073 18270073) (.lf 19423142 19720731)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_95_p1 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213894801925010013972120731648, 0, true⟩ ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13004332 13004332) (.lf 15621247 15621247)) (.spT (.lf 12975909 12975909) (.lf 15591180 15591180))) (.spC (.spT (.lf 18238162 18238162) (.lf 19394565 19692009)) (.spT (.lf 18206452 18206452) (.lf 19366182 19663627)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_95_p2 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24834625 24834625) (.lf 30073442 30073442)) (.spT (.lf 24762510 24762510) (.lf 29994693 29994693))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_95_p3 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423213972173177465350239301926912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12947655 12947655) (.lf 15561298 15561298)) (.spT (.lf 12919569 12919569) (.lf 15531600 15531600))) (.spC (.spT (.lf 18174942 18174942) (.lf 19333295 19631224)) (.spT (.lf 18143630 18143630) (.lf 19295590 19593519)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_95_p4 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213972173177465350239301926912, 0, true⟩ ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12891651 12891651) (.lf 15502082 15502082)) (.spT (.lf 12863897 12863897) (.lf 15472745 15472745))) (.spC (.spT (.lf 18112514 18112514) (.lf 19267472 19565257)) (.spT (.lf 18081592 18081592) (.lf 19229895 19527680)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_95_p5 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24691349 24691349) (.lf 29917019 29917019)) (.spT (.lf 24621123 24621123) (.lf 29840398 29840398))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_95_p6 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423214049544429920686506483122176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12836308 12836308) (.lf 15443585 15443585)) (.spT (.lf 12808880 12808880) (.lf 15414603 15414603))) (.spC (.spT (.lf 18050863 18050863) (.lf 19206149 19509975)) (.spT (.lf 18020326 18020326) (.lf 19168655 19472481)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_95_p7 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214049544429920686506483122176, 0, true⟩ ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12781614 12781614) (.lf 15385796 15385796)) (.spT (.lf 12754507 12754507) (.lf 15357162 15357162))) (.spC (.spT (.lf 17989977 17989977) (.lf 19140694 19438781)) (.spT (.lf 17959816 17959816) (.lf 19112670 19410757)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_95_p8 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24551817 24551817) (.lf 29764814 29764814)) (.spT (.lf 24483414 24483414) (.lf 29690247 29690247))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_95_p9 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423214126915682376022773664317440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12727559 12727559) (.lf 15328700 15328700)) (.spT (.lf 12700767 12700767) (.lf 15300409 15300409))) (.spC (.spT (.lf 17929842 17929842) (.lf 19084659 19383147)) (.spT (.lf 17900051 17900051) (.lf 19047420 19345908)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_95_p10 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214126915682376022773664317440, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12674130 12674130) (.lf 15272287 15272287)) (.spT (.lf 12647648 12647648) (.lf 15244333 15244333))) (.spC (.spT (.lf 17870444 17870444) (.lf 19010255 19304805)) (.spT (.lf 17841018 17841018) (.lf 18991708 19286259)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_95_p11 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24415899 24415899) (.lf 29616679 29616679)) (.spT (.lf 24349256 24349256) (.lf 29544094 29544094))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_95 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13061694 13061694) (.lf 15681941 15681941)) (.spT (.lf 13032927 13032927) (.lf 15651500 15651500))) (.spC (.spT (.lf 18302188 18302188) (.lf 19461115 19758704)) (.spT (.lf 18270073 18270073) (.lf 19423142 19720731)))) (.spT (.spC (.spT (.lf 13004332 13004332) (.lf 15621247 15621247)) (.spT (.lf 12975909 12975909) (.lf 15591180 15591180))) (.spC (.spT (.lf 18238162 18238162) (.lf 19394565 19692009)) (.spT (.lf 18206452 18206452) (.lf 19366182 19663627))))) (.spC (.spT (.lf 24834625 24834625) (.lf 30073442 30073442)) (.spT (.lf 24762510 24762510) (.lf 29994693 29994693)))) (.spT (.spC (.spT (.spC (.spT (.lf 12947655 12947655) (.lf 15561298 15561298)) (.spT (.lf 12919569 12919569) (.lf 15531600 15531600))) (.spC (.spT (.lf 18174942 18174942) (.lf 19333295 19631224)) (.spT (.lf 18143630 18143630) (.lf 19295590 19593519)))) (.spT (.spC (.spT (.lf 12891651 12891651) (.lf 15502082 15502082)) (.spT (.lf 12863897 12863897) (.lf 15472745 15472745))) (.spC (.spT (.lf 18112514 18112514) (.lf 19267472 19565257)) (.spT (.lf 18081592 18081592) (.lf 19229895 19527680))))) (.spC (.spT (.lf 24691349 24691349) (.lf 29917019 29917019)) (.spT (.lf 24621123 24621123) (.lf 29840398 29840398))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12836308 12836308) (.lf 15443585 15443585)) (.spT (.lf 12808880 12808880) (.lf 15414603 15414603))) (.spC (.spT (.lf 18050863 18050863) (.lf 19206149 19509975)) (.spT (.lf 18020326 18020326) (.lf 19168655 19472481)))) (.spT (.spC (.spT (.lf 12781614 12781614) (.lf 15385796 15385796)) (.spT (.lf 12754507 12754507) (.lf 15357162 15357162))) (.spC (.spT (.lf 17989977 17989977) (.lf 19140694 19438781)) (.spT (.lf 17959816 17959816) (.lf 19112670 19410757))))) (.spC (.spT (.lf 24551817 24551817) (.lf 29764814 29764814)) (.spT (.lf 24483414 24483414) (.lf 29690247 29690247)))) (.spT (.spC (.spT (.spC (.spT (.lf 12727559 12727559) (.lf 15328700 15328700)) (.spT (.lf 12700767 12700767) (.lf 15300409 15300409))) (.spC (.spT (.lf 17929842 17929842) (.lf 19084659 19383147)) (.spT (.lf 17900051 17900051) (.lf 19047420 19345908)))) (.spT (.spC (.spT (.lf 12674130 12674130) (.lf 15272287 15272287)) (.spT (.lf 12647648 12647648) (.lf 15244333 15244333))) (.spC (.spT (.lf 17870444 17870444) (.lf 19010255 19304805)) (.spT (.lf 17841018 17841018) (.lf 18991708 19286259))))) (.spC (.spT (.lf 24415899 24415899) (.lf 29616679 29616679)) (.spT (.lf 24349256 24349256) (.lf 29544094 29544094)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213894801925010013972120731648, 0, true⟩) (by decide +kernel) c4_B0b_sub_95_p0 c4_B0b_sub_95_p1) c4_B0b_sub_95_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213972173177465350239301926912, 0, true⟩) (by decide +kernel) c4_B0b_sub_95_p3 c4_B0b_sub_95_p4) c4_B0b_sub_95_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214049544429920686506483122176, 0, true⟩) (by decide +kernel) c4_B0b_sub_95_p6 c4_B0b_sub_95_p7) c4_B0b_sub_95_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214126915682376022773664317440, 0, true⟩) (by decide +kernel) c4_B0b_sub_95_p9 c4_B0b_sub_95_p10) c4_B0b_sub_95_p11)))

private theorem c4_B0b_sub_96_p0 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214204286934831359040845512704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12621318 12621318) (.lf 15216545 15216545)) (.spT (.lf 12595140 12595140) (.lf 15188921 15188921))) (.spC (.spT (.lf 17811771 17811771) (.lf 18958840 19255008)) (.spT (.lf 17782703 17782703) (.lf 18931068 19227237)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_96_p1 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214204286934831359040845512704, 0, true⟩ ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12569112 12569112) (.lf 15161461 15161461)) (.spT (.lf 12543233 12543233) (.lf 15134163 15134163))) (.spC (.spT (.lf 17753811 17753811) (.lf 18903264 19199292)) (.spT (.lf 17725094 17725094) (.lf 18875588 19171616)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_96_p2 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24283470 24283470) (.lf 29472474 29472474)) (.spT (.lf 24218526 24218526) (.lf 29401802 29401802))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_96_p3 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423214281658187286695308026707968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12517501 12517501) (.lf 15107026 15107026)) (.spT (.lf 12491916 12491916) (.lf 15080048 15080048))) (.spC (.spT (.lf 17696551 17696551) (.lf 18838865 19135243)) (.spT (.lf 17668180 17668180) (.lf 18811282 19107661)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_96_p4 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214281658187286695308026707968, 0, true⟩ ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12466476 12466476) (.lf 15053228 15053228)) (.spT (.lf 12441180 12441180) (.lf 15026564 15026564))) (.spC (.spT (.lf 17639979 17639979) (.lf 18783574 19079812)) (.spT (.lf 17611948 17611948) (.lf 18756086 19052324)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_96_p5 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24154410 24154410) (.lf 29332063 29332063)) (.spT (.lf 24091108 24091108) (.lf 29263241 29263241))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_96_p6 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423214359029439742031575207903232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12416026 12416026) (.lf 15000055 15000055)) (.spT (.lf 12391014 12391014) (.lf 14973701 14973701))) (.spC (.spT (.lf 17584084 17584084) (.lf 18724035 19020591)) (.spT (.lf 17556387 17556387) (.lf 18696634 18993190)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_96_p7 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214359029439742031575207903232, 0, true⟩ ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12366142 12366142) (.lf 14947499 14947499)) (.spT (.lf 12341409 12341409) (.lf 14921448 14921448))) (.spC (.spT (.lf 17528855 17528855) (.lf 18673456 18973971)) (.spT (.lf 17501487 17501487) (.lf 18636984 18937499)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_96_p8 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24028606 24028606) (.lf 29195319 29195319)) (.spT (.lf 23966891 23966891) (.lf 29128283 29128283))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_96_p9 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423214436400692197367842389098496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12316814 12316814) (.lf 14895547 14895547)) (.spT (.lf 12292356 12292356) (.lf 14869796 14869796))) (.spC (.spT (.lf 17474280 17474280) (.lf 18609684 18902736)) (.spT (.lf 17447235 17447235) (.lf 18582410 18875463)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_96_p10 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214436400692197367842389098496, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12268034 12268034) (.lf 14844192 14844192)) (.spT (.lf 12243846 12243846) (.lf 14818734 14818734))) (.spC (.spT (.lf 17420349 17420349) (.lf 18555292 18848192)) (.spT (.lf 17393621 17393621) (.lf 18537171 18830072)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_96_p11 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23905949 23905949) (.lf 29062118 29062118)) (.spT (.lf 23845768 23845768) (.lf 28996810 28996810))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_96 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12621318 12621318) (.lf 15216545 15216545)) (.spT (.lf 12595140 12595140) (.lf 15188921 15188921))) (.spC (.spT (.lf 17811771 17811771) (.lf 18958840 19255008)) (.spT (.lf 17782703 17782703) (.lf 18931068 19227237)))) (.spT (.spC (.spT (.lf 12569112 12569112) (.lf 15161461 15161461)) (.spT (.lf 12543233 12543233) (.lf 15134163 15134163))) (.spC (.spT (.lf 17753811 17753811) (.lf 18903264 19199292)) (.spT (.lf 17725094 17725094) (.lf 18875588 19171616))))) (.spC (.spT (.lf 24283470 24283470) (.lf 29472474 29472474)) (.spT (.lf 24218526 24218526) (.lf 29401802 29401802)))) (.spT (.spC (.spT (.spC (.spT (.lf 12517501 12517501) (.lf 15107026 15107026)) (.spT (.lf 12491916 12491916) (.lf 15080048 15080048))) (.spC (.spT (.lf 17696551 17696551) (.lf 18838865 19135243)) (.spT (.lf 17668180 17668180) (.lf 18811282 19107661)))) (.spT (.spC (.spT (.lf 12466476 12466476) (.lf 15053228 15053228)) (.spT (.lf 12441180 12441180) (.lf 15026564 15026564))) (.spC (.spT (.lf 17639979 17639979) (.lf 18783574 19079812)) (.spT (.lf 17611948 17611948) (.lf 18756086 19052324))))) (.spC (.spT (.lf 24154410 24154410) (.lf 29332063 29332063)) (.spT (.lf 24091108 24091108) (.lf 29263241 29263241))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12416026 12416026) (.lf 15000055 15000055)) (.spT (.lf 12391014 12391014) (.lf 14973701 14973701))) (.spC (.spT (.lf 17584084 17584084) (.lf 18724035 19020591)) (.spT (.lf 17556387 17556387) (.lf 18696634 18993190)))) (.spT (.spC (.spT (.lf 12366142 12366142) (.lf 14947499 14947499)) (.spT (.lf 12341409 12341409) (.lf 14921448 14921448))) (.spC (.spT (.lf 17528855 17528855) (.lf 18673456 18973971)) (.spT (.lf 17501487 17501487) (.lf 18636984 18937499))))) (.spC (.spT (.lf 24028606 24028606) (.lf 29195319 29195319)) (.spT (.lf 23966891 23966891) (.lf 29128283 29128283)))) (.spT (.spC (.spT (.spC (.spT (.lf 12316814 12316814) (.lf 14895547 14895547)) (.spT (.lf 12292356 12292356) (.lf 14869796 14869796))) (.spC (.spT (.lf 17474280 17474280) (.lf 18609684 18902736)) (.spT (.lf 17447235 17447235) (.lf 18582410 18875463)))) (.spT (.spC (.spT (.lf 12268034 12268034) (.lf 14844192 14844192)) (.spT (.lf 12243846 12243846) (.lf 14818734 14818734))) (.spC (.spT (.lf 17420349 17420349) (.lf 18555292 18848192)) (.spT (.lf 17393621 17393621) (.lf 18537171 18830072))))) (.spC (.spT (.lf 23905949 23905949) (.lf 29062118 29062118)) (.spT (.lf 23845768 23845768) (.lf 28996810 28996810)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214204286934831359040845512704, 0, true⟩) (by decide +kernel) c4_B0b_sub_96_p0 c4_B0b_sub_96_p1) c4_B0b_sub_96_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214281658187286695308026707968, 0, true⟩) (by decide +kernel) c4_B0b_sub_96_p3 c4_B0b_sub_96_p4) c4_B0b_sub_96_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214359029439742031575207903232, 0, true⟩) (by decide +kernel) c4_B0b_sub_96_p6 c4_B0b_sub_96_p7) c4_B0b_sub_96_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214436400692197367842389098496, 0, true⟩) (by decide +kernel) c4_B0b_sub_96_p9 c4_B0b_sub_96_p10) c4_B0b_sub_96_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13061694 13061694) (.lf 15681941 15681941)) (.spT (.lf 13032927 13032927) (.lf 15651500 15651500))) (.spC (.spT (.lf 18302188 18302188) (.lf 19461115 19758704)) (.spT (.lf 18270073 18270073) (.lf 19423142 19720731)))) (.spT (.spC (.spT (.lf 13004332 13004332) (.lf 15621247 15621247)) (.spT (.lf 12975909 12975909) (.lf 15591180 15591180))) (.spC (.spT (.lf 18238162 18238162) (.lf 19394565 19692009)) (.spT (.lf 18206452 18206452) (.lf 19366182 19663627))))) (.spC (.spT (.lf 24834625 24834625) (.lf 30073442 30073442)) (.spT (.lf 24762510 24762510) (.lf 29994693 29994693)))) (.spT (.spC (.spT (.spC (.spT (.lf 12947655 12947655) (.lf 15561298 15561298)) (.spT (.lf 12919569 12919569) (.lf 15531600 15531600))) (.spC (.spT (.lf 18174942 18174942) (.lf 19333295 19631224)) (.spT (.lf 18143630 18143630) (.lf 19295590 19593519)))) (.spT (.spC (.spT (.lf 12891651 12891651) (.lf 15502082 15502082)) (.spT (.lf 12863897 12863897) (.lf 15472745 15472745))) (.spC (.spT (.lf 18112514 18112514) (.lf 19267472 19565257)) (.spT (.lf 18081592 18081592) (.lf 19229895 19527680))))) (.spC (.spT (.lf 24691349 24691349) (.lf 29917019 29917019)) (.spT (.lf 24621123 24621123) (.lf 29840398 29840398))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12836308 12836308) (.lf 15443585 15443585)) (.spT (.lf 12808880 12808880) (.lf 15414603 15414603))) (.spC (.spT (.lf 18050863 18050863) (.lf 19206149 19509975)) (.spT (.lf 18020326 18020326) (.lf 19168655 19472481)))) (.spT (.spC (.spT (.lf 12781614 12781614) (.lf 15385796 15385796)) (.spT (.lf 12754507 12754507) (.lf 15357162 15357162))) (.spC (.spT (.lf 17989977 17989977) (.lf 19140694 19438781)) (.spT (.lf 17959816 17959816) (.lf 19112670 19410757))))) (.spC (.spT (.lf 24551817 24551817) (.lf 29764814 29764814)) (.spT (.lf 24483414 24483414) (.lf 29690247 29690247)))) (.spT (.spC (.spT (.spC (.spT (.lf 12727559 12727559) (.lf 15328700 15328700)) (.spT (.lf 12700767 12700767) (.lf 15300409 15300409))) (.spC (.spT (.lf 17929842 17929842) (.lf 19084659 19383147)) (.spT (.lf 17900051 17900051) (.lf 19047420 19345908)))) (.spT (.spC (.spT (.lf 12674130 12674130) (.lf 15272287 15272287)) (.spT (.lf 12647648 12647648) (.lf 15244333 15244333))) (.spC (.spT (.lf 17870444 17870444) (.lf 19010255 19304805)) (.spT (.lf 17841018 17841018) (.lf 18991708 19286259))))) (.spC (.spT (.lf 24415899 24415899) (.lf 29616679 29616679)) (.spT (.lf 24349256 24349256) (.lf 29544094 29544094)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12621318 12621318) (.lf 15216545 15216545)) (.spT (.lf 12595140 12595140) (.lf 15188921 15188921))) (.spC (.spT (.lf 17811771 17811771) (.lf 18958840 19255008)) (.spT (.lf 17782703 17782703) (.lf 18931068 19227237)))) (.spT (.spC (.spT (.lf 12569112 12569112) (.lf 15161461 15161461)) (.spT (.lf 12543233 12543233) (.lf 15134163 15134163))) (.spC (.spT (.lf 17753811 17753811) (.lf 18903264 19199292)) (.spT (.lf 17725094 17725094) (.lf 18875588 19171616))))) (.spC (.spT (.lf 24283470 24283470) (.lf 29472474 29472474)) (.spT (.lf 24218526 24218526) (.lf 29401802 29401802)))) (.spT (.spC (.spT (.spC (.spT (.lf 12517501 12517501) (.lf 15107026 15107026)) (.spT (.lf 12491916 12491916) (.lf 15080048 15080048))) (.spC (.spT (.lf 17696551 17696551) (.lf 18838865 19135243)) (.spT (.lf 17668180 17668180) (.lf 18811282 19107661)))) (.spT (.spC (.spT (.lf 12466476 12466476) (.lf 15053228 15053228)) (.spT (.lf 12441180 12441180) (.lf 15026564 15026564))) (.spC (.spT (.lf 17639979 17639979) (.lf 18783574 19079812)) (.spT (.lf 17611948 17611948) (.lf 18756086 19052324))))) (.spC (.spT (.lf 24154410 24154410) (.lf 29332063 29332063)) (.spT (.lf 24091108 24091108) (.lf 29263241 29263241))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12416026 12416026) (.lf 15000055 15000055)) (.spT (.lf 12391014 12391014) (.lf 14973701 14973701))) (.spC (.spT (.lf 17584084 17584084) (.lf 18724035 19020591)) (.spT (.lf 17556387 17556387) (.lf 18696634 18993190)))) (.spT (.spC (.spT (.lf 12366142 12366142) (.lf 14947499 14947499)) (.spT (.lf 12341409 12341409) (.lf 14921448 14921448))) (.spC (.spT (.lf 17528855 17528855) (.lf 18673456 18973971)) (.spT (.lf 17501487 17501487) (.lf 18636984 18937499))))) (.spC (.spT (.lf 24028606 24028606) (.lf 29195319 29195319)) (.spT (.lf 23966891 23966891) (.lf 29128283 29128283)))) (.spT (.spC (.spT (.spC (.spT (.lf 12316814 12316814) (.lf 14895547 14895547)) (.spT (.lf 12292356 12292356) (.lf 14869796 14869796))) (.spC (.spT (.lf 17474280 17474280) (.lf 18609684 18902736)) (.spT (.lf 17447235 17447235) (.lf 18582410 18875463)))) (.spT (.spC (.spT (.lf 12268034 12268034) (.lf 14844192 14844192)) (.spT (.lf 12243846 12243846) (.lf 14818734 14818734))) (.spC (.spT (.lf 17420349 17420349) (.lf 18555292 18848192)) (.spT (.lf 17393621 17393621) (.lf 18537171 18830072))))) (.spC (.spT (.lf 23905949 23905949) (.lf 29062118 29062118)) (.spT (.lf 23845768 23845768) (.lf 28996810 28996810)))))) = true) :=
  ⟨c4_B0b_sub_95, c4_B0b_sub_96⟩
